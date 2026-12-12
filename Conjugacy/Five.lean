import Conjugacy.TraceDefs

/-! Trace conjugacy in SmallSemigroup(5,255), the example after
Theorem 4.1 in Jack's preprint. The element order is 0,1,2,3,4. -/

namespace Jack

inductive Five where
  | z | a | b | e | s
  deriving DecidableEq

namespace Five

def prod : Five → Five → Five
  | z, _ => z
  | a, e => a
  | a, s => b
  | a, _ => z
  | b, e => b
  | b, s => a
  | b, _ => z
  | e, x => x
  | s, z => z
  | s, a => b
  | s, b => a
  | s, e => s
  | s, s => e

instance : SG Five where
  mul := prod
  assoc x y w := by cases x <;> cases y <;> cases w <;> rfl

theorem size : Size Five 5 := by
  refine ⟨[z,a,b,e,s], by decide, rfl, ?_⟩
  intro x
  cases x <;> decide

theorem related : Tr a b ∧ H a b :=
  ⟨⟨z, z, z, z, ⟨⟨1, rfl⟩, rfl⟩, ⟨⟨1, rfl⟩, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩,
    .inr ⟨⟨s, rfl⟩, ⟨s, rfl⟩, ⟨s, rfl⟩, ⟨s, rfl⟩⟩⟩

theorem outside : ¬ G a b := by
  rintro (h | ⟨K, ha, _⟩)
  · cases h
  · obtain ⟨v, _, hv, _⟩ := K.inv ha
    have h : z = a := calc
      z = a * a * v := rfl
      _ = a * (a * v) := assoc _ _ _
      _ = a := by rw [hv, (K.ident ha).2]
    cases h

end Five

theorem tr_five : ∃ (S : Type) (_ : SG S), Size S 5 ∧
    ∃ a b : S, (Tr a b ∧ H a b) ∧ ¬ G a b :=
  ⟨Five, inferInstance, Five.size, Five.a, Five.b, Five.related, Five.outside⟩

end Jack
