import Conjugacy.Basic

/-! The implication from subgroup conjugacy to H-related unit conjugacy.
The counting argument only needs cancellation inside a subgroup.
The example uses the symmetries of a triangle with a new identity adjoined. -/

namespace Jack

variable {S : Type} [SG S]

private theorem cancelLeft (K : Subgroup S) {x y z : S}
    (hx : K.mem x) (hy : K.mem y) (hz : K.mem z) (w : x * y = x * z) : y = z := by
  obtain ⟨u, _, _, hi⟩ := K.inv hx
  have h := congrArg (fun r => u * r) w
  simpa only [← assoc, hi, (K.ident hy).1, (K.ident hz).1] using h

private theorem cancelRight (K : Subgroup S) {x y z : S}
    (hx : K.mem x) (hy : K.mem y) (hz : K.mem z) (w : y * x = z * x) : y = z := by
  obtain ⟨u, _, hi, _⟩ := K.inv hx
  have h := congrArg (fun r => r * u) w
  simpa only [assoc, hi, (K.ident hy).2, (K.ident hz).2] using h

/-- The first five distinct elements are e, x, y, xy and yx. Use x²
unless x² = e, in which case xyx gives a sixth element. -/
private theorem sixDistinct (K : Subgroup S) {x y : S}
    (px : K.mem x) (py : K.mem y) (ne : x * y ≠ y * x) :
    ∃ z, K.mem z ∧ [z, K.e, x, y, x * y, y * x].Nodup := by
  let e := K.e
  have pe := K.one
  obtain ⟨ex, xe⟩ := K.ident px
  obtain ⟨ey, ye⟩ := K.ident py
  have hx : x ≠ e := by grind
  have hy : y ≠ e := by grind
  have xy : x ≠ y := by grind
  have xy0 : x * y ≠ e := by
    have := cancelLeft K px (K.mul py px) pe
    have := assoc x y x
    grind
  have yx0 : y * x ≠ e := by
    have := cancelLeft K py (K.mul px py) pe
    have := assoc y x y
    grind
  have front : [e, x, y, x * y, y * x].Nodup := by
    have := cancelLeft K px py pe
    have := cancelRight K px py pe
    have := cancelLeft K py px pe
    have := cancelRight K py px pe
    simp only [List.nodup_cons, List.mem_cons]
    grind
  by_cases h : x * x = e
  · refine ⟨x * y * x, K.mul (K.mul px py) px, List.nodup_cons.mpr ⟨?_, front⟩⟩
    have := cancelRight K px (K.mul px py) px
    have := cancelRight K px (K.mul px py) pe
    have := cancelRight K px (K.mul px py) py
    have := cancelLeft K (K.mul px py) px pe
    have := (K.ident (K.mul px py)).2
    have := cancelLeft K px py pe
    have := cancelRight K py px pe
    have := assoc (x * y) x x
    simp only [List.mem_cons]
    grind
  · refine ⟨x * x, K.mul px px, List.nodup_cons.mpr ⟨?_, front⟩⟩
    have := cancelLeft K px px pe
    have := cancelLeft K px px py
    have := cancelRight K px px py
    have := assoc x x x
    simp only [List.mem_cons]
    grind

private theorem subgroupFull (hs : AtMost S 6) (K : Subgroup S) {x y : S}
    (px : K.mem x) (py : K.mem y) (ne : x * y ≠ y * x) : ∀ t : S, K.mem t := by
  obtain ⟨z, pz, hd⟩ := sixDistinct K px py ne
  intro t
  by_cases ht : t ∈ [z, K.e, x, y, x * y, y * x]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pz
    · exact K.one
    · exact px
    · exact py
    · exact K.mul px py
    · exact K.mul py px
  · have h := hs _ (List.nodup_cons.mpr ⟨ht, hd⟩)
    exact False.elim (Nat.not_succ_le_self 6 h)

/-- Every subgroup-conjugate pair is H-related. -/
theorem subgroup_H {a b : S} (h : G a b) : H a b := by
  rcases h with h | ⟨K, pa, pb, _⟩
  · exact .inl h
  obtain ⟨u, _, au, ua⟩ := K.inv pa
  obtain ⟨v, _, bv, vb⟩ := K.inv pb
  refine .inr ⟨⟨b * u, ?_⟩, ⟨a * v, ?_⟩, ⟨u * b, ?_⟩, ⟨v * a, ?_⟩⟩
  · rw [assoc, ua, (K.ident pb).2]
  · rw [assoc, vb, (K.ident pa).2]
  · rw [← assoc, au, (K.ident pb).1]
  · rw [← assoc, bv, (K.ident pa).1]

/-- In an ambient semigroup of size at most six, any subgroup
witnessing conjugacy of distinct elements exhausts the carrier. -/
theorem reverse_small (hs : AtMost S 6) {a b : S} (h : G a b) : U a b ∧ H a b := by
  refine ⟨?_, subgroup_H h⟩
  by_cases hab : a = b
  · exact .inl hab
  obtain ⟨K, pa, _, g, u, pg, _, gu, ug, w⟩ := h.resolve_left hab
  have ne : g * a ≠ a * g := by
    intro hc
    rw [hc, assoc, gu, (K.ident pa).2] at w
    exact hab w
  have full := subgroupFull hs K pg pa ne
  refine .inr ⟨K.e, u, g, fun t => K.ident (full t), ug, gu, w, ?_⟩
  rw [← w, ← assoc, ← assoc, ug, (K.ident pa).1, assoc, ug, (K.ident pa).2]

namespace Triangle

/-- Indices 0–2 encode rotations, 3–5 reflections, and 6 a new identity.
An old index i + 3j represents the affine map z ↦ i + (-1)^j z mod 3. -/
def comp (x y : Fin 7) : Fin 7 :=
  if x = 6 then y else if y = 6 then x else
    let t := if x.val < 3 then y.val % 3 else 3 - y.val % 3
    ⟨(x.val + t) % 3 + 3 * ((x.val / 3 + y.val / 3) % 2), by omega⟩

def rev (x : Fin 7) : Fin 7 :=
  if x = 1 then 2 else if x = 2 then 1 else x

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
@[instance_reducible] def law : SG (Fin 7) where
  mul := comp
  assoc := by
    change ∀ x y z, comp (comp x y) z = comp x (comp y z)
    decide +kernel

attribute [local instance] law

def old : Subgroup (Fin 7) where
  mem x := x ≠ 6
  e := 0
  one := by decide
  mul := by
    have h : ∀ x y, x ≠ 6 → y ≠ 6 → comp x y ≠ 6 := by decide +kernel
    exact fun {x y} => h x y
  ident := by
    have h : ∀ x, x ≠ 6 → comp 0 x = x ∧ comp x 0 = x := by decide +kernel
    exact fun {x} => h x
  inv := by
    have h : ∀ x, x ≠ 6 → rev x ≠ 6 ∧ comp x (rev x) = 0 ∧ comp (rev x) x = 0 :=
      by decide +kernel
    exact fun {x} hx => ⟨rev x, h x hx⟩

theorem card : Size (Fin 7) 7 :=
  ⟨[0, 1, 2, 3, 4, 5, 6], by decide, rfl, by decide⟩

theorem global : IdOn (6 : Fin 7) := by
  change ∀ x, comp 6 x = x ∧ comp x 6 = x
  decide +kernel

theorem witness : G (1 : Fin 7) 2 ∧ ¬ U (1 : Fin 7) 2 := by
  constructor
  · exact .inr ⟨old, by change (1 : Fin 7) ≠ 6; decide, by change (2 : Fin 7) ≠ 6; decide,
      3, 3, by change (3 : Fin 7) ≠ 6; decide, by change (3 : Fin 7) ≠ 6; decide, rfl, rfl, rfl⟩
  · rintro (h | ⟨e, u, v, he, huv, _, w, _⟩)
    · exact (by decide : (1 : Fin 7) ≠ 2) h
    · have h6 : e = 6 := (global e).2.symm.trans (he 6).1
      have units : ∀ x y, comp x y = 6 → x = 6 ∧ y = 6 := by decide +kernel
      obtain ⟨rfl, rfl⟩ := units u v (huv.trans h6)
      exact (by decide : (1 : Fin 7) ≠ 2) w

end Triangle

/-- A seven-element monoid witnesses failure of the reverse implication. -/
theorem reverse_seven : ∃ (S : Type) (_ : SG S), Size S 7 ∧ ∃ a b : S, G a b ∧ ¬ U a b :=
  ⟨Fin 7, Triangle.law, Triangle.card, 1, 2, Triangle.witness⟩

end Jack
