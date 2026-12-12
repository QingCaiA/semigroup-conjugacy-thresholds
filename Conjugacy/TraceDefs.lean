import Conjugacy.Basic

/-! Positive powers, trace conjugacy and the reflexive transitive closure of
primary conjugacy. The index 0 of posPower denotes the first power. -/

namespace Jack

variable {S : Type} [SG S]

def posPower (a : S) : Nat → S
  | 0 => a
  | n + 1 => posPower a n * a

def IdemPower (a e : S) : Prop :=
  (∃ n, posPower a n = e) ∧ e * e = e

def Tr (a b : S) : Prop :=
  ∃ e f g h : S, IdemPower a e ∧ IdemPower b f ∧
    g * h * g = g ∧ h * g * h = h ∧ h * g = e ∧ g * h = f ∧
    g * (e * a) * h = f * b

inductive PStar (a : S) : S → Prop
  | refl : PStar a a
  | step {b u v : S} : PStar a b → u * v = b → PStar a (v * u)

end Jack
