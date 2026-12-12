import Conjugacy.Count
import Conjugacy.Layers

/-! An antichain for Araújo et al., arXiv:2301.04252v3, Problem 7.16,
and the antichain branch of arXiv:1503.00915v2, Problem 6.21. -/
namespace Jack
variable {S : Type} [SG S]

def Guard (n : Nat) (S : Type) [SG S] : Prop := CountL S 0 ∨ CountL S (n+2)

def A (n : Nat) (a b : S) : Prop :=
  a=b ∨ (U a b ∧ H a b) ∧ Guard n S

theorem A_subset (n : Nat) (a b : S) : A n a b → U a b ∧ H a b := by
  rintro (rfl | ⟨p,_⟩)
  · exact ⟨.inl rfl,.inl rfl⟩
  · exact p

theorem A_equiv (n : Nat) : Equivalence (A n (S := S)) := by
  refine ⟨fun _ => .inl rfl, ?_, ?_⟩
  · rintro a b (rfl | ⟨p,q⟩)
    · exact .inl rfl
    · exact .inr ⟨U_H_equiv.symm p,q⟩
  · rintro a b c (rfl | ⟨p,q⟩) h
    · exact h
    · exact .inr ⟨U_H_equiv.trans p (A_subset n b c h),q⟩

theorem A_group (n : Nat) {K : Subgroup S} (hall : ∀ x, K.mem x) (a b : S) :
    A n a b ↔ G a b := by
  refine ⟨fun h => (group_iff hall a b).mp (A_subset n a b h),?_⟩
  intro h
  by_cases w : a=b
  · exact .inl w
  refine .inr ⟨(group_iff hall a b).mpr h,.inl ⟨[],by simp,rfl,?_⟩⟩
  intro t
  refine ⟨fun e => False.elim (List.not_mem_nil e),?_⟩
  intro ht
  obtain ⟨y,_,_,yt⟩ := K.inv (hall t)
  have collapse (z : S) : z=K.e := by
    calc
      z = y*t*z := by rw [yt,(K.ident (hall z)).1]
      _ = K.e := by rw [assoc,ht z,yt]
  exact False.elim (w ((collapse a).trans (collapse b).symm))

open Layered in
theorem A_separates (n m : Nat) :
    A n (mid false : Layered (Fin (m+2))) (mid true) ↔ n=m := by
  constructor
  · rintro (h | ⟨_,h|h⟩)
    · cases h
    · have := count_unique h (layer_count m)
      omega
    · have := count_unique h (layer_count m)
      omega
  · rintro rfl
    exact .inr ⟨related,.inr (layer_count _)⟩

namespace FO
open Term Formula

def familyForm (n : Nat) : Formula :=
  either (eq (var 0) (var 1))
    (both (both uForm hForm) (either (countForm 0) (countForm (n+2))))

theorem family_iff (n : Nat) (ρ : Nat → S) :
    holds ρ (familyForm n) ↔ A n (ρ 0) (ρ 1) := by
  change (ρ 0 = ρ 1 ∨ (U (ρ 0) (ρ 1) ∧ H (ρ 0) (ρ 1)) ∧
    (holds ρ (countForm 0) ∨ holds ρ (countForm (n+2)))) ↔ _
  rw [count_iff, count_iff]
  exact Iff.rfl
end FO

theorem A_solves (n : Nat) : Answers93 (fun _ _ => A n) := by
  refine ⟨⟨FO.familyForm n,fun _ _ ρ => FO.family_iff n ρ⟩,fun _ _ => A_equiv n,
    fun _ _ _ h => A_group n h, fun _ _ => A_subset n,?_,?_⟩
  · refine ⟨Layered Unit,inferInstance,.mid false,.mid true,Layered.related,?_⟩
    rintro (h | ⟨_,h|h⟩)
    · cases h
    · have := count_unique h seven_count
      omega
    · have := count_unique h seven_count
      omega
  · exact ⟨Layered (Fin (n+2)),inferInstance,.mid false,.mid true,
      (A_separates n n).mpr rfl, Layered.outside⟩

/-- Quantify over ordered pairs of distinct indices. Each direction of
non-inclusion gets a concrete separating semigroup and a pair in it. -/
def Antichain (R : Nat → ∀ (T : Type), [SG T] → T → T → Prop) : Prop :=
  (∀ i, Answers93 (R i)) ∧
  (∀ i j, i ≠ j → ∃ (T : Type) (_ : SG T), ∃ a b : T, R i T a b ∧ ¬ R j T a b)

theorem problem716 : ∃ R, Antichain R := by
  refine ⟨fun n _ _ => A n, A_solves, ?_⟩
  intro i j ne
  exact ⟨Layered (Fin (i+2)),inferInstance,.mid false,.mid true,
    (A_separates i i).mpr rfl, fun h => ne ((A_separates j i).mp h).symm⟩

end Jack
