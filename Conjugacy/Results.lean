import Conjugacy.Adjoin
import Conjugacy.Small
import Conjugacy.Otto
import Conjugacy.Five
import Conjugacy.Refinement

/-! Exact thresholds for Jack's Problem 9.1, with the consequences for
Problem 9.2 and the first arrow of Theorem 4.1. Numbering follows v1. -/
namespace Jack
variable {S : Type} [SG S]

/-- The principal right and left ideals of a, allowing a formal identity. -/
def ideals (a b : S) : Prop :=
  (∀ t : S, (t = a ∨ ∃ x, a*x=t) ↔ (t = b ∨ ∃ y, b*y=t)) ∧
  (∀ t : S, (t = a ∨ ∃ x, x*a=t) ↔ (t = b ∨ ∃ y, y*b=t))

theorem h_ideals (a b : S) : H a b ↔ ideals a b := by
  constructor
  · rintro (rfl | ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,⟨w,hw⟩⟩)
    · exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    constructor <;> intro t <;> constructor <;> rintro (rfl | ⟨u,rfl⟩) <;> right
    · exact ⟨w,hw⟩
    · exact ⟨w*u,by rw [← assoc,hw]⟩
    · exact ⟨z,hz⟩
    · exact ⟨z*u,by rw [← assoc,hz]⟩
    · exact ⟨y,hy⟩
    · exact ⟨u*y,by rw [assoc,hy]⟩
    · exact ⟨x,hx⟩
    · exact ⟨u*x,by rw [assoc,hx]⟩
  rintro ⟨r,l⟩
  by_cases ab : a=b
  · exact .inl ab
  exact .inr ⟨((l b).mpr (.inl rfl)).resolve_left (Ne.symm ab),
    ((l a).mp (.inl rfl)).resolve_left ab,
    ((r b).mpr (.inl rfl)).resolve_left (Ne.symm ab),
    ((r a).mp (.inl rfl)).resolve_left ab⟩

def Epigroup (S : Type) [SG S] : Prop :=
  ∀ a : S, ∃ (n : Nat) (K : Subgroup S), K.mem (posPower a n)

theorem finite_epi {n : Nat} (hs : AtMost S n) : Epigroup S := by
  intro a
  obtain ⟨_,⟨i,rfl⟩,he⟩ := idem_exists hs a
  exact ⟨i,localGroup _ he,(localGroup _ he).one⟩

theorem natural_small (hs : AtMost S 6) (a b : S) : (N a b ∧ H a b) ↔ G a b :=
  ⟨fun h => (primary_small hs a b).mp ⟨n_pstar h.1,h.2⟩,fun h => ⟨g_n h,subgroup_H h⟩⟩

theorem unit_small (hs : AtMost S 6) (a b : S) : (U a b ∧ H a b) ↔ G a b :=
  ⟨fun h => (natural_small hs a b).mp ⟨u_n h.1,h.2⟩,reverse_small hs⟩

/-- The same pair separates three relations from subgroup conjugacy. -/
theorem simultaneous_seven : ∃ (T : Type) (_ : SG T), Size T 7 ∧
    ∃ a b : T, U a b ∧ N a b ∧ PStar a b ∧ H a b ∧ ¬ G a b := by
  obtain ⟨T,sg,s,a,b,⟨u,h⟩,ng⟩ := forward_seven
  exact ⟨T,sg,s,a,b,u,u_n u,n_pstar (u_n u),h,ng⟩

abbrev Family := ∀ {T : Type}, [SG T] → T → T → Prop

def Through (R : Family) (n : Nat) : Prop :=
  ∀ (T : Type) [SG T], AtMost T n → ∀ a b : T, (R a b ∧ H a b) ↔ G a b

def Threshold (R : Family) (k : Nat) : Prop := ∀ n, Through R n ↔ n ≤ k

private theorem sharp {R : Family} {k : Nat} (lo : Through R k)
    (hi : ∃ (T : Type) (_ : SG T), Size T (k+1) ∧
      ∃ a b : T, (R a b ∧ H a b) ∧ ¬ G a b) : Threshold R k := by
  intro n
  constructor
  · intro h
    obtain ⟨T,sg,s,a,b,r,g⟩ := hi
    apply Nat.le_of_not_lt
    intro lt
    exact g ((h T (fun l hd => Nat.le_trans (s.atMost l hd) lt) a b).mp r)
  · intro le T sg hs
    exact lo T (fun l hd => Nat.le_trans (hs l hd) le)

theorem threshold_o : Threshold O 2 := sharp (fun _ _ => otto_small) otto_three
theorem threshold_tr : Threshold Tr 4 := sharp (fun _ _ => trace_small) tr_five
theorem threshold_pstar : Threshold PStar 6 := by
  apply sharp (fun _ _ => primary_small)
  obtain ⟨T,sg,s,a,b,_,_,p,h,g⟩ := simultaneous_seven
  exact ⟨T,sg,s,a,b,⟨p,h⟩,g⟩
theorem threshold_n : Threshold N 6 := by
  apply sharp (fun _ _ => natural_small)
  obtain ⟨T,sg,s,a,b,_,n,_,h,g⟩ := simultaneous_seven
  exact ⟨T,sg,s,a,b,⟨n,h⟩,g⟩
theorem threshold_u : Threshold U 6 := sharp (fun _ _ => unit_small) forward_seven

theorem problem91 : Threshold O 2 ∧ Threshold Tr 4 ∧ Threshold PStar 6 ∧
    Threshold N 6 ∧ Threshold U 6 :=
  ⟨threshold_o,threshold_tr,threshold_pstar,threshold_n,threshold_u⟩

theorem below_thirteen : ¬ Through U 12 := fun h =>
  (by decide : ¬ 12 ≤ 6) ((threshold_u 12).mp h)

/-- Read the first inclusion in Theorem 4.1 literally, in the direction
from subgroup conjugacy to conjugation by global units. -/
theorem reverse_threshold (n : Nat) :
    (∀ (T : Type) [SG T], AtMost T n → ∀ a b : T, G a b → U a b ∧ H a b) ↔ n ≤ 6 := by
  constructor
  · intro h
    obtain ⟨T,sg,s,a,b,g,nu⟩ := reverse_seven
    apply Nat.le_of_not_lt
    intro lt
    exact nu (h T (fun l hd => Nat.le_trans (s.atMost l hd) lt) a b g).1
  · intro le T sg hs a b
    exact reverse_small (fun l hd => Nat.le_trans (hs l hd) le)

/-- The witness for 9.2 already occurs on p.6 of the source. -/
theorem problem92 : ∃ (T : Type) (_ : SG T), Epigroup T ∧ Size T 5 ∧
    ∃ a b : T, Tr a b ∧ H a b ∧ ¬ PStar a b := by
  obtain ⟨T,sg,s,a,b,⟨t,h⟩,ng⟩ := tr_five
  have bound : AtMost T 6 := fun l hd => Nat.le_trans (s.atMost l hd) (by decide)
  exact ⟨T,sg,finite_epi s.atMost,s,a,b,t,h,fun p => ng ((primary_small bound a b).mp ⟨p,h⟩)⟩

theorem trace_primary_threshold (n : Nat) :
    (∀ (T : Type) [SG T], AtMost T n → ∀ a b : T, Tr a b ∧ H a b → PStar a b) ↔ n ≤ 4 := by
  constructor
  · intro h
    obtain ⟨T,sg,_,s,a,b,t,r,np⟩ := problem92
    apply Nat.le_of_not_lt
    intro lt
    exact np (h T (fun l hd => Nat.le_trans (s.atMost l hd) lt) a b ⟨t,r⟩)
  · intro le T sg hs a b h
    exact g_pstar ((trace_small (fun l hd => Nat.le_trans (hs l hd) le) a b).mp h)

end Jack
