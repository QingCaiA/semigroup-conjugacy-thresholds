import Conjugacy.Relations

/-! A pair of small models and a first-order conjugacy relation. -/
namespace Jack

variable {S : Type} [SG S]

def Absorbing (z : S) : Prop := ∀ x : S, z * x = z ∧ x * z = z

def C (a b : S) : Prop :=
  a = b ∨ (U a b ∧ H a b) ∧ ¬ ∃ z : S, Absorbing z

/-- Two bits of units act on the two middle elements, one bit on each side.
The bottom elements form a left-zero ideal. -/
inductive Layered (B : Type) where
  | unit (l r : Bool)
  | mid (i : Bool)
  | low (j : B)
  deriving DecidableEq

namespace Layered
variable {B : Type} [Inhabited B]

def prod : Layered B → Layered B → Layered B
  | unit l r, unit s t => unit (l ^^ s) (r ^^ t)
  | unit l _, mid i => mid (l ^^ i)
  | unit _ _, low j => low j
  | mid i, unit _ r => mid (i ^^ r)
  | mid _, _ => low default
  | low j, _ => low j

instance : SG (Layered B) where
  mul := prod
  assoc x y z := by
    change prod (prod x y) z = prod x (prod y z)
    cases x <;> cases y <;> cases z <;> simp [prod]

theorem identity : IdOn (unit false false : Layered B) := by
  intro x
  change prod (unit false false) x = x ∧ prod x (unit false false) = x
  cases x <;> simp [prod]

theorem related : U (mid false : Layered B) (mid true) ∧
    H (mid false : Layered B) (mid true) :=
  ⟨.inr ⟨unit false false, unit true false, unit true false,
      identity, rfl, rfl, rfl, rfl⟩,
    .inr ⟨⟨unit true false, rfl⟩, ⟨unit true false, rfl⟩,
      ⟨unit false true, rfl⟩, ⟨unit false true, rfl⟩⟩⟩

theorem outside : ¬ G (mid false : Layered B) (mid true) := by
  rintro (he | ⟨K, ha, _⟩)
  · cases he
  · obtain ⟨v, _, hv, _⟩ := K.inv ha
    have h : (low default : Layered B) = mid false := calc
      _ = (mid false : Layered B) * mid false * v := rfl
      _ = mid false * (mid false * v) := assoc _ _ _
      _ = mid false := by rw [hv, (K.ident ha).2]
    cases h

theorem seven : Size (Layered Unit) 7 := by
  refine ⟨[unit false false, unit false true, unit true false, unit true true,
    mid false, mid true, low ()], by decide, rfl, ?_⟩
  rintro (⟨_ | _, _ | _⟩ | ⟨_ | _⟩ | ⟨⟨⟩⟩) <;> decide

theorem eight : Size (Layered Bool) 8 := by
  refine ⟨[unit false false, unit false true, unit true false, unit true true,
    mid false, mid true, low false, low true], by decide, rfl, ?_⟩
  rintro (⟨_ | _, _ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩) <;> decide

theorem zero_seven : Absorbing (low () : Layered Unit) := by
  rintro (⟨_, _⟩ | ⟨_⟩ | ⟨⟨⟩⟩) <;> exact ⟨rfl, rfl⟩

theorem no_zero_eight : ¬ ∃ z : Layered Bool, Absorbing z := by
  rintro ⟨z, hz⟩
  have h : (low true : Layered Bool) = low false :=
    (hz (low true)).2.trans (hz (low false)).2.symm
  cases h

theorem strict : ¬ C (mid false : Layered Unit) (mid true) := by
  rintro (h | ⟨_, h⟩)
  · cases h
  · exact h ⟨_, zero_seven⟩

end Layered

theorem forward_seven : ∃ (S : Type) (_ : SG S), Size S 7 ∧
    ∃ a b : S, (U a b ∧ H a b) ∧ ¬ G a b :=
  ⟨Layered Unit, inferInstance, Layered.seven, .mid false, .mid true,
    Layered.related, Layered.outside⟩

theorem strict_seven : ∃ (S : Type) (_ : SG S), Size S 7 ∧
    ∃ a b : S, (U a b ∧ H a b) ∧ ¬ C a b :=
  ⟨Layered Unit, inferInstance, Layered.seven, .mid false, .mid true,
    Layered.related, Layered.strict⟩

theorem distinct_eight : ∃ (S : Type) (_ : SG S), Size S 8 ∧
    ∃ a b : S, C a b ∧ ¬ G a b :=
  ⟨Layered Bool, inferInstance, Layered.eight, .mid false, .mid true,
    .inr ⟨Layered.related, Layered.no_zero_eight⟩, Layered.outside⟩


/-! Terms and formulas use natural numbers as variable names. The only
nonlogical symbol in the language is binary multiplication. -/
namespace FO

inductive Term where
  | var (i : Nat)
  | mul (t u : Term)

inductive Formula where
  | eq (t u : Term)
  | both (p q : Formula)
  | either (p q : Formula)
  | neg (p : Formula)
  | ex (i : Nat) (p : Formula)
  | all (i : Nat) (p : Formula)

def eval (ρ : Nat → S) : Term → S
  | .var i => ρ i
  | .mul t u => eval ρ t * eval ρ u

def bind (ρ : Nat → S) (i : Nat) (x : S) : Nat → S :=
  fun j => if j = i then x else ρ j

def holds (ρ : Nat → S) : Formula → Prop
  | .eq t u => eval ρ t = eval ρ u
  | .both p q => holds ρ p ∧ holds ρ q
  | .either p q => holds ρ p ∨ holds ρ q
  | .neg p => ¬ holds ρ p
  | .ex i p => ∃ x : S, holds (bind ρ i x) p
  | .all i p => ∀ x : S, holds (bind ρ i x) p

open Term Formula

/-- Variable 2 is the prospective identity. -/
def idForm : Formula :=
  all 5 (both (eq (mul (var 2) (var 5)) (var 5))
              (eq (mul (var 5) (var 2)) (var 5)))

/-- Variables 3, 4 represent mutually inverse units. -/
def uForm : Formula :=
  either (eq (var 0) (var 1))
    (ex 2 (ex 3 (ex 4
      (both idForm
        (both (eq (mul (var 3) (var 4)) (var 2))
          (both (eq (mul (var 4) (var 3)) (var 2))
            (both (eq (mul (mul (var 4) (var 0)) (var 3)) (var 1))
                  (eq (mul (mul (var 3) (var 1)) (var 4)) (var 0)))))))))

def hForm : Formula :=
  either (eq (var 0) (var 1))
    (both (ex 2 (eq (mul (var 2) (var 0)) (var 1)))
      (both (ex 2 (eq (mul (var 2) (var 1)) (var 0)))
        (both (ex 2 (eq (mul (var 0) (var 2)) (var 1)))
              (ex 2 (eq (mul (var 1) (var 2)) (var 0))))))

def zeroForm : Formula :=
  ex 2 (all 3 (both (eq (mul (var 2) (var 3)) (var 2))
                    (eq (mul (var 3) (var 2)) (var 2))))

def cForm : Formula :=
  either (eq (var 0) (var 1)) (both (both uForm hForm) (neg zeroForm))

theorem interpret (ρ : Nat → S) : holds ρ cForm ↔ C (ρ 0) (ρ 1) := Iff.rfl

end FO

theorem C_subset (a b : S) : C a b → U a b ∧ H a b := by
  rintro (rfl | ⟨h, _⟩)
  · exact ⟨.inl rfl, .inl rfl⟩
  · exact h

theorem absorbing_group {K : Subgroup S} (hall : ∀ x, K.mem x)
    {z : S} (hz : Absorbing z) (a b : S) : a = b := by
  obtain ⟨v, _, hv, _⟩ := K.inv (hall z)
  have he : z = K.e := (hz v).1.symm.trans hv
  rw [he] at hz
  have f (x : S) : x = K.e := (K.ident (hall x)).1.symm.trans (hz x).1
  exact (f a).trans (f b).symm


theorem C_equiv : Equivalence (C (S := S)) := by
  refine ⟨fun _ => .inl rfl, ?_, ?_⟩
  · rintro a b (rfl | ⟨h, hn⟩)
    · exact .inl rfl
    · exact .inr ⟨U_H_equiv.symm h, hn⟩
  · rintro a b c (rfl | ⟨h, hn⟩) k
    · exact k
    · exact .inr ⟨U_H_equiv.trans h (C_subset b c k), hn⟩

theorem C_group {K : Subgroup S} (hall : ∀ x, K.mem x) (a b : S) :
    C a b ↔ G a b := by
  refine ⟨fun h => (group_iff hall a b).mp (C_subset a b h), ?_⟩
  intro h
  by_cases he : a = b
  · exact .inl he
  · refine .inr ⟨(group_iff hall a b).mpr h, ?_⟩
    rintro ⟨_, hz⟩
    exact he (absorbing_group hall hz a b)

/-- The full existential statement. The one formula must work on every
semigroup, for every assignment of values to the variable names.
The last two clauses witness strict inclusion and distinction from G. -/
def Answers93 (R : ∀ (T : Type), [SG T] → T → T → Prop) : Prop :=
  (∃ φ : FO.Formula, ∀ (T : Type) [SG T] (ρ : Nat → T),
    FO.holds ρ φ ↔ R T (ρ 0) (ρ 1)) ∧
  (∀ (T : Type) [SG T], Equivalence (R T)) ∧
  (∀ (T : Type) [SG T] (K : Subgroup T), (∀ x, K.mem x) →
    ∀ a b : T, R T a b ↔ G a b) ∧
  (∀ (T : Type) [SG T] (a b : T), R T a b → U a b ∧ H a b) ∧
  (∃ (T : Type) (_ : SG T), ∃ a b : T, (U a b ∧ H a b) ∧ ¬ R T a b) ∧
  (∃ (T : Type) (_ : SG T), ∃ a b : T, R T a b ∧ ¬ G a b)

theorem problem93 : ∃ R, Answers93 R := by
  refine ⟨@C, ⟨FO.cForm, fun _ _ ρ => FO.interpret ρ⟩,
    fun _ _ => C_equiv, fun _ _ _ hall => C_group hall,
    fun _ _ => C_subset, ?_, ?_⟩
  · obtain ⟨T, sg, _, p⟩ := strict_seven
    exact ⟨T, sg, p⟩
  · obtain ⟨T, sg, _, p⟩ := distinct_eight
    exact ⟨T, sg, p⟩

end Jack
