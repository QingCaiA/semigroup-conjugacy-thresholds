import Conjugacy.Relations
import Conjugacy.Trace

/-! A small nongroup H-class has very few possible multipliers. -/
namespace Jack
variable {S : Type} [SG S] {a b c e : S}

theorem units_of_H (he : e * e = e) (h : H e b) : UnitAt e b := by
  rcases h with rfl | ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,⟨w,hw⟩⟩
  · exact ⟨he,he,e,he,he,he,he⟩
  have eb : e * b = b := by rw [← hz, ← assoc, he]
  have be : b * e = b := by rw [← hx, assoc, he]
  have uy : e * y * e = e * w * e := by
    have r : e*y*e = e*w*e := calc
      _ = e*y*(b*w)*e := by rw [hw, assoc _ e e, he]
      _ = _ := by rw [← assoc _ b, assoc e y, hy, he]
    exact r
  refine ⟨eb,be,e*y*e,?_,?_,?_,?_⟩
  · rw [← assoc, ← assoc, he]
  · rw [assoc, he]
  · rw [uy, ← assoc, ← assoc, be, hw, he]
  · rw [assoc, eb, assoc, hy, he]

def Together (a b : S) : Prop := ∃ K : Subgroup S, K.mem a ∧ K.mem b

private theorem from_power {i : Nat} (he : posPower a i * posPower a i = posPower a i)
    (fix : posPower a i * a = a) (h : H a b) : Together a b := by
  have ea : H (posPower a i) a := by
    cases i with
    | zero => exact .inl rfl
    | succ j =>
      exact .inr ⟨⟨a, (power_comm a _).trans fix⟩, ⟨posPower a j, rfl⟩,
        ⟨a,fix⟩,⟨posPower a j,power_comm a j⟩⟩
  exact ⟨localGroup _ he, units_of_H he ea, units_of_H he (ea.trans h)⟩

structure Low (a : S) : Prop where
  sq : a * a ≠ a
  rt : ∀ x, a * a * x ≠ a
  lt : ∀ x, x * (a * a) ≠ a

theorem low_of_separate {n : Nat} (hs : AtMost S n) (h : H a b)
    (sep : ¬ Together a b) : Low a := by
  obtain ⟨_,⟨k,rfl⟩,he⟩ := idem_exists hs a
  have bad : posPower a k * a ≠ a := fun eq => sep (from_power he eq h)
  constructor
  · exact fun eq => sep (from_power (i := 0) eq eq h)
  · intro x hx
    have f (i : Nat) : ∃ y, posPower a i * y = a := by
      induction i with
      | zero => exact ⟨a*x, by rw [posPower, ← assoc,hx]⟩
      | succ i ih =>
        obtain ⟨y,hy⟩ := ih
        exact ⟨y*x, by rw [posPower, ← power_comm, ← assoc, assoc a, hy,hx]⟩
    obtain ⟨y,hy⟩ := f k
    exact bad ((congrArg (posPower a k * ·) hy.symm).trans (by rw [← assoc, he, hy]))
  · intro x hx
    have f (i : Nat) : ∃ y, y * posPower a i = a := by
      induction i with
      | zero => exact ⟨x*a, by change x*a*a=a; rw [assoc,hx]⟩
      | succ i ih =>
        obtain ⟨y,hy⟩ := ih
        exact ⟨x*y, by rw [posPower, assoc, ← assoc y, hy,hx]⟩
    obtain ⟨y,hy⟩ := f k
    apply bad
    rw [← power_comm]
    exact (congrArg (· * posPower a k) hy.symm).trans (by rw [assoc, he, hy])

/-- A distinct H-mate supplies multipliers even for a itself. -/
structure Pair (a b : S) : Prop where
  ne : a ≠ b
  h : H a b
  low : Low a

namespace Pair
variable (p : Pair a b)
include p

theorem factors {t : S} (ht : H a t) :
    (∃ x, x*a=t) ∧ (∃ y, y*t=a) ∧ (∃ z, a*z=t) ∧ (∃ w, t*w=a) := by
  rcases ht with rfl | h
  · obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,⟨w,hw⟩⟩ := p.h.resolve_left p.ne
    have l : ∃ i, i*a=a := ⟨y*x, by rw [assoc,hx,hy]⟩
    have r : ∃ i, a*i=a := ⟨z*w, by rw [← assoc,hz,hw]⟩
    exact ⟨l,l,r,r⟩
  · exact h

theorem outside : ¬ H a (a*a) := by
  intro h
  obtain ⟨x,hx⟩ := (p.factors h).2.2.2
  exact p.low.rt x hx

def Acts (a x : S) : Prop := H a (x*a) ∨ H a (a*x)

theorem disjoint {x : S} (hx : Acts a x) : ¬ H a x ∧ x ≠ a*a := by
  constructor
  · intro h
    obtain ⟨⟨l,hl⟩,_,⟨r,hr⟩,_⟩ := p.factors h
    rcases hx with h' | h'
    · obtain ⟨u,hu⟩ := (p.factors h').2.1
      exact p.low.lt (u*l) (by rw [assoc, ← assoc l,hl,hu])
    · obtain ⟨u,hu⟩ := (p.factors h').2.2.2
      exact p.low.rt (r*u) (by rw [← assoc, assoc a a r,hr,hu])
  · rintro rfl
    rcases hx with h' | h'
    · obtain ⟨u,hu⟩ := (p.factors h').2.1
      exact p.low.lt (u*a) (by rw [assoc, ← assoc a,hu])
    · obtain ⟨u,hu⟩ := (p.factors h').2.2.2
      exact p.low.rt (a*u) (by rw [← assoc, assoc a a a,hu])

theorem fresh {x : S} (hx : Acts a x) : a ≠ x ∧ b ≠ x ∧ a*a ≠ x := by
  obtain ⟨h,i⟩ := p.disjoint hx
  exact ⟨fun w => h (.inl w),fun w => h (w ▸ p.h),Ne.symm i⟩

theorem base : [a,b,a*a].Nodup := by
  have h : b ≠ a*a := fun w => p.outside (w ▸ p.h)
  simp [p.ne,h,Ne.symm p.low.sq]

theorem five : ∃ x y, [a,b,a*a,x,y].Nodup ∧ x*a=b ∧ y*a=a := by
  obtain ⟨x,hx⟩ := (p.factors p.h).1
  obtain ⟨y,hy⟩ := (p.factors (.inl rfl)).1
  have fx := p.fresh (x:=x) (.inl (hx.symm ▸ p.h))
  have fy := p.fresh (x:=y) (.inl (.inl hy.symm))
  have h := p.base
  refine ⟨x,y,?_,hx,hy⟩
  simp only [List.nodup_cons,List.mem_cons] at *
  have := p.ne
  grind

end Pair
end Jack
