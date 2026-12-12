import Std

/-! Semigroups and the three relations of Jack, arXiv:2411.16284v1, §§2,4. -/
namespace Jack

class SG (S : Type) extends Mul S where
  assoc (x y z : S) : x * y * z = x * (y * z)

export SG (assoc)

def AtMost (S : Type) (n : Nat) : Prop :=
  ∀ l : List S, l.Nodup → l.length ≤ n

def Size (S : Type) (n : Nat) : Prop :=
  ∃ l : List S, l.Nodup ∧ l.length = n ∧ ∀ x : S, x ∈ l

theorem Size.atMost {S : Type} {n : Nat} (h : Size S n) : AtMost S n := by
  obtain ⟨l, _, rfl, hc⟩ := h
  intro t ht
  exact ht.length_le_of_subset (fun {x} _ => hc x)

variable {S : Type} [SG S]

def IdOn (e : S) : Prop := ∀ x : S, e * x = x ∧ x * e = x

def H (a b : S) : Prop :=
  a = b ∨ ((∃ x, x * a = b) ∧ (∃ y, y * b = a) ∧
    (∃ z, a * z = b) ∧ (∃ w, b * w = a))

def U (a b : S) : Prop :=
  a = b ∨ ∃ e u v : S, IdOn e ∧ u * v = e ∧ v * u = e ∧
    v * a * u = b ∧ u * b * v = a

structure Subgroup (S : Type) [SG S] where
  mem : S → Prop
  e : S
  one : mem e
  mul {x y : S} : mem x → mem y → mem (x * y)
  ident {x : S} : mem x → e * x = x ∧ x * e = x
  inv {x : S} : mem x → ∃ y, mem y ∧ x * y = e ∧ y * x = e

def G (a b : S) : Prop :=
  a = b ∨ ∃ K : Subgroup S, K.mem a ∧ K.mem b ∧
    ∃ g h : S, K.mem g ∧ K.mem h ∧ g * h = K.e ∧ h * g = K.e ∧ g * a * h = b

end Jack
