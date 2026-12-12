import Conjugacy.CountDefs

/-! A closed first-order sentence for each finite count of left zeros.
The variables numbered below k store the values already chosen. Variable k
is used to test membership in that list and k+1 to test the left-zero law. -/
namespace Jack.FO
open Term Formula

variable {S : Type}

private def entries (ρ : Nat → S) : Nat → List S
  | 0 => []
  | k + 1 => ρ k :: entries ρ k

private theorem entries_bind (ρ : Nat → S) (j : Nat) (x : S) (k : Nat) (h : k ≤ j) :
    entries (bind ρ j x) k = entries ρ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ne : k ≠ j := by omega
    rw [entries, entries, ih (by omega)]
    simp [bind, ne]

variable [SG S]

private def taut : Formula := all 0 (eq (var 0) (var 0))

private theorem taut_iff (ρ : Nat → S) : holds ρ taut := by
  rw [taut, holds]
  intro x
  exact Eq.refl _

private def member (i : Nat) : Nat → Formula
  | 0 => neg taut
  | k + 1 => either (eq (var i) (var k)) (member i k)

private theorem member_iff (ρ : Nat → S) (i k : Nat) :
    holds ρ (member i k) ↔ ρ i ∈ entries ρ k := by
  induction k with
  | zero => simp only [member, holds, taut_iff, not_true_eq_false, entries, List.not_mem_nil]
  | succ k ih =>
    rw [member, holds, ih, entries, List.mem_cons, holds, eval, eval]

private def pairwiseNe : Nat → Formula
  | 0 => taut
  | k + 1 => both (neg (member k k)) (pairwiseNe k)

private theorem pairwiseNe_iff (ρ : Nat → S) (k : Nat) :
    holds ρ (pairwiseNe k) ↔ (entries ρ k).Nodup := by
  induction k with
  | zero => simp only [pairwiseNe, taut_iff, entries, List.nodup_nil]
  | succ k ih =>
    rw [pairwiseNe, holds, holds, member_iff, ih, entries, List.nodup_cons]

private def isLeft (k : Nat) : Formula :=
  all (k+1) (eq (mul (var k) (var (k+1))) (var k))

private theorem isLeft_iff (ρ : Nat → S) (k : Nat) :
    holds ρ (isLeft k) ↔ LeftZero (ρ k) := by
  simp [isLeft, holds, eval, bind, LeftZero]

private def same (p q : Formula) : Formula :=
  either (both p q) (both (neg p) (neg q))

private theorem same_iff (ρ : Nat → S) (p q : Formula) :
    holds ρ (same p q) ↔ (holds ρ p ↔ holds ρ q) := by
  simp only [same, holds]
  exact ⟨by rintro (⟨h,k⟩ | ⟨h,k⟩)
            · exact ⟨fun _ => k, fun _ => h⟩
            · exact ⟨fun hp => False.elim (h hp), fun hq => False.elim (k hq)⟩,
    fun h => (Classical.em (holds ρ p)).elim
      (fun hp => .inl ⟨hp, h.mp hp⟩) (fun hp => .inr ⟨hp, fun hq => hp (h.mpr hq)⟩)⟩

private def check (k : Nat) : Formula :=
  both (pairwiseNe k) (all k (same (member k k) (isLeft k)))

private def complete (l : List S) : Prop :=
  l.Nodup ∧ ∀ t, t ∈ l ↔ LeftZero t

private theorem check_iff (ρ : Nat → S) (k : Nat) :
    holds ρ (check k) ↔ complete (entries ρ k) := by
  rw [check, holds, pairwiseNe_iff, holds, complete]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro x
  rw [same_iff, member_iff, isLeft_iff, entries_bind ρ k x k (Nat.le_refl k)]
  simp [bind]

private def choose (k : Nat) : Nat → Formula
  | 0 => check k
  | n + 1 => ex k (choose (k+1) n)

private theorem choose_iff (ρ : Nat → S) (k n : Nat) :
    holds ρ (choose k n) ↔ ∃ l : List S, l.length = n ∧ complete (l.reverse ++ entries ρ k) := by
  induction n generalizing k ρ with
  | zero => simp [choose, check_iff]
  | succ n ih =>
    rw [choose, holds]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨l, hl, hc⟩ := (ih (bind ρ k x) (k+1)).mp hx
      refine ⟨x :: l, by simp [hl], ?_⟩
      rw [entries, entries_bind ρ k x k (Nat.le_refl k)] at hc
      simpa [bind] using hc
    · rintro ⟨_ | ⟨x,l⟩, hl, hc⟩
      · simp at hl
      · refine ⟨x, (ih (bind ρ k x) (k+1)).mpr ⟨l, by simpa using hl, ?_⟩⟩
        rw [entries, entries_bind ρ k x k (Nat.le_refl k)]
        simpa [bind] using hc

def countForm (n : Nat) : Formula := choose 0 n

theorem count_iff (ρ : Nat → S) (n : Nat) :
    holds ρ (countForm n) ↔ CountL S n := by
  rw [countForm, choose_iff, entries]
  constructor
  · rintro ⟨l, hl, hc⟩
    rw [List.append_nil] at hc
    exact ⟨l.reverse, hc.1, by simpa using hl, hc.2⟩
  · rintro ⟨l, hd, hl, hm⟩
    exact ⟨l.reverse, by simpa using hl, by simpa using (show complete l from ⟨hd, hm⟩)⟩

end Jack.FO
