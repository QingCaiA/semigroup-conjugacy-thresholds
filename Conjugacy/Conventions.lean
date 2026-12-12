import Conjugacy.Results

/-! Resolve the diagonal ambiguity between §2 and the use of equivalence
classes in §4. The distinction disappears on every distinct pair. -/
namespace Jack
variable {S : Type} [SG S] {a b : S}

/-- Positive-length closure of the displayed primary relation, both factors in S. -/
inductive PPlus (a : S) : S → Prop
  | single {u v : S} : u*v=a → PPlus a (v*u)
  | step {b u v : S} : PPlus a b → u*v=b → PPlus a (v*u)

theorem plus_star (h : PPlus a b) : PStar a b := by
  induction h with
  | single eq => exact .step .refl eq
  | step _ eq ih => exact .step ih eq

theorem star_iff (a b : S) : PStar a b ↔ a=b ∨ PPlus a b := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | step _ eq ih =>
      rcases ih with rfl | p
      · exact .inr (.single eq)
      · exact .inr (.step p eq)
  · rintro (rfl | h)
    · exact .refl
    · exact plus_star h

/-- Positive-length closure with factors in the identity extension. -/
theorem star_extension (a b : S) : PStar a b ↔ PPlus (some a) (some b) := by
  constructor
  · intro h
    induction h with
    | refl => exact .single (u := none) (v := some a) rfl
    | step _ eq ih =>
      exact .step ih (u := some _) (v := some _) (congrArg some eq)
  · have lift {w : Option S} (h : PPlus (some a) w) : ∃ t, w = some t ∧ PStar a t := by
      induction h with
      | @single u v eq =>
        cases u <;> cases v
        · contradiction
        · exact ⟨a,eq,.refl⟩
        · exact ⟨a,eq,.refl⟩
        · exact ⟨_,rfl,.step .refl (Option.some.inj eq)⟩
      | @step d u v _ eq ih =>
        obtain ⟨t,rfl,p⟩ := ih
        cases u <;> cases v
        · contradiction
        · exact ⟨t,eq,p⟩
        · exact ⟨t,eq,p⟩
        · exact ⟨_,rfl,.step p (Option.some.inj eq)⟩
    intro h
    obtain ⟨t,eq,p⟩ := lift h
    exact (Option.some.inj eq).symm ▸ p

theorem units_monoid {e : S} (he : IdOn e) (a b : S) :
    U a b ↔ ∃ u v, u*v=e ∧ v*u=e ∧ v*a*u=b ∧ u*b*v=a := by
  constructor
  · rintro (rfl | ⟨f,u,v,hf,h,k,x,y⟩)
    · have ha : e*a*e=a := by rw [(he a).1,(he a).2]
      exact ⟨e,e,(he e).1,(he e).1,ha,ha⟩
    · have w : f=e := (he f).2.symm.trans (hf e).1
      exact ⟨u,v,h.trans w,k.trans w,x,y⟩
  · rintro ⟨u,v,w⟩
    exact .inr ⟨e,u,v,he,w⟩

theorem units_without_identity (no : ¬ ∃ e : S, IdOn e) (a b : S) :
    U a b ↔ a=b := by
  constructor
  · rintro (h | ⟨e,_,_,he,_⟩)
    · exact h
    · exact False.elim (no ⟨e,he⟩)
  · exact Or.inl

namespace NullPair
@[instance_reducible] def law : SG Bool where
  mul _ _ := false
  assoc _ _ _ := rfl

attribute [local instance] law

theorem size : Size Bool 2 := ⟨[false,true], by decide, rfl, by decide⟩

theorem missing : G true true ∧ H true true ∧ ¬ PPlus true true := by
  refine ⟨.inl rfl,.inl rfl,?_⟩
  have bad {x : Bool} (h : PPlus true x) : False := by
    induction h with
    | single eq => contradiction
    | step _ _ ih => exact ih
  exact bad
end NullPair

/-- Result for a strictly positive number of internal swaps, diagonal included. -/
theorem positive_threshold : Threshold PPlus 1 := by
  intro n
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro lt
    letI := NullPair.law
    have hs : AtMost Bool n := fun l hd => Nat.le_trans (NullPair.size.atMost l hd) lt
    exact NullPair.missing.2.2 ((h Bool hs true true).mpr NullPair.missing.1).1
  · intro le T sg hs x y
    have all (u v : T) : u=v := by
      by_cases w : u=v
      · exact w
      · have z := hs [u,v] (by simp [w])
        simp at z
        omega
    have eq := all x y
    subst y
    have p : PPlus x (x*x) := .single (all (x*x) x)
    rw [all (x*x) x] at p
    exact ⟨fun _ => .inl rfl,fun _ => ⟨p,.inl rfl⟩⟩

theorem positive_distinct_threshold (n : Nat) :
    (∀ (T : Type) [SG T], AtMost T n → ∀ a b : T, a ≠ b →
      ((PPlus a b ∧ H a b) ↔ G a b)) ↔ n ≤ 6 := by
  rw [← threshold_pstar]
  constructor
  · intro h T sg hs x y
    change (PStar x y ∧ H x y) ↔ G x y
    rw [star_iff]
    by_cases w : x=y
    · subst y
      exact ⟨fun _ => .inl rfl,fun _ => ⟨.inl rfl,.inl rfl⟩⟩
    · rw [or_iff_right w]
      exact h T hs x y w
  · intro h T sg hs x y w
    have r : (PStar x y ∧ H x y) ↔ G x y := h T hs x y
    rw [star_iff,or_iff_right w] at r
    exact r

end Jack
