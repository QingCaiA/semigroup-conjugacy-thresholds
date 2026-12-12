import Conjugacy.CountDefs

/-! In the layered models the left zeros are exactly the bottom layer. -/
namespace Jack

theorem count_unique {S : Type} [SG S] {n m : Nat}
    (x : CountL S n) (y : CountL S m) : n = m := by
  obtain ⟨l, hl, rfl, pl⟩ := x
  obtain ⟨r, hr, rfl, pr⟩ := y
  exact Nat.le_antisymm
    (hl.length_le_of_subset (fun {t} h => (pr t).mpr ((pl t).mp h)))
    (hr.length_le_of_subset (fun {t} h => (pl t).mpr ((pr t).mp h)))

open Layered

private theorem count_bottom {B : Type} [Inhabited B] {n : Nat}
    (sz : Size B n) : CountL (Layered B) n := by
  obtain ⟨l, hl, rfl, all⟩ := sz
  refine ⟨l.map low, ?_, List.length_map _, ?_⟩
  · apply List.pairwise_map.mpr
    exact hl.imp (fun h eq => h (low.inj eq))
  intro t
  rw [List.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    intro y
    cases y <;> rfl
  · intro h
    have e := h (low default)
    cases t with
    | unit _ _ => cases e
    | mid _ => cases e
    | low i => exact ⟨i, all i, rfl⟩

theorem layer_count (n : Nat) : CountL (Layered (Fin (n+2))) (n+2) :=
  count_bottom ⟨List.finRange (n+2), List.nodup_finRange _, List.length_finRange,
    List.mem_finRange⟩

theorem seven_count : CountL (Layered Unit) 1 :=
  count_bottom ⟨[()], by decide, rfl, fun x => by cases x; decide⟩

end Jack
