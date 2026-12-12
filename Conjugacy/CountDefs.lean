import Conjugacy.Refinement

namespace Jack

def LeftZero {S : Type} [SG S] (x : S) : Prop := ∀ y : S, x*y=x

def CountL (S : Type) [SG S] (n : Nat) : Prop :=
  ∃ l : List S, l.Nodup ∧ l.length = n ∧ ∀ t : S, t ∈ l ↔ LeftZero t

end Jack
