import Conjugacy.Trace

/-! Natural conjugacy and the effect of adjoining a fresh identity.
The original formulas allow trace and natural conjugators in S¹.
A fresh identity can always be used for this test, including when S
already has an identity. -/

namespace Jack

variable {S : Type} [SG S]

def N (a b : S) : Prop :=
  a = b ∨ ∃ g h : S, a * g = g * b ∧ b * h = h * a ∧
    h * a * g = b ∧ g * b * h = a

namespace Adjoin

/-- The identity is none. Embedded elements are some x. -/
def product : Option S → Option S → Option S
  | none, y => y
  | some x, none => some x
  | some x, some y => some (x * y)

instance law : SG (Option S) where
  mul := product
  assoc := by
    intro x y z
    change product (product x y) z = product x (product y z)
    cases x <;> cases y <;> cases z <;> simp only [product, Jack.assoc]

theorem identity : IdOn (none : Option S) := by
  intro x
  cases x <;> exact ⟨rfl, rfl⟩

theorem product_some (x y : S) : some x * some y = some (x * y) := rfl

theorem power_some (a : S) (n : Nat) : posPower (some a) n = some (posPower a n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [posPower, ih]; rfl

theorem idem_some (a : S) (r : Option S) :
    IdemPower (some a) r ↔ ∃ e : S, r = some e ∧ IdemPower a e := by
  constructor
  · rintro ⟨⟨n, rfl⟩, id⟩
    rw [power_some, product_some] at id
    exact ⟨_, power_some a n, ⟨n, rfl⟩, Option.some.inj id⟩
  · rintro ⟨e, rfl, ⟨n, hn⟩, id⟩
    exact ⟨⟨n, by rw [power_some, hn]⟩, by rw [product_some, id]⟩

end Adjoin

def TrOne (a b : S) : Prop := Tr (some a) (some b)

def NOne (a b : S) : Prop :=
  ∃ g h : Option S, some a * g = g * some b ∧ some b * h = h * some a ∧
    h * some a * g = some b ∧ g * some b * h = some a

/-- Neither trace witness can be the new identity. If one is, its
regularity equation forces the other to be the new identity too,
contradicting the positive power condition. -/
theorem tr_adjoin (a b : S) : Tr a b ↔ TrOne a b := by
  constructor
  · rintro ⟨e, f, g, h, pe, pf, ghg, hgh, hg, gh, w⟩
    exact ⟨some e, some f, some g, some h,
      (Adjoin.idem_some _ _).mpr ⟨e, rfl, pe⟩,
      (Adjoin.idem_some _ _).mpr ⟨f, rfl, pf⟩,
      congrArg some ghg, congrArg some hgh, congrArg some hg, congrArg some gh,
      congrArg some w⟩
  · rintro ⟨r, s, g, h, pr, ps, ghg, hgh, hg, gh, w⟩
    obtain ⟨e, rfl, pe⟩ := (Adjoin.idem_some _ _).mp pr
    obtain ⟨f, rfl, pf⟩ := (Adjoin.idem_some _ _).mp ps
    cases g <;> cases h
    · change none = some e at hg
      contradiction
    · change some _ = none at ghg
      contradiction
    · change some _ = none at hgh
      contradiction
    · exact ⟨e, f, _, _, pe, pf, Option.some.inj ghg, Option.some.inj hgh,
        Option.some.inj hg, Option.some.inj gh, Option.some.inj w⟩

theorem n_adjoin (a b : S) : N a b ↔ NOne a b := by
  constructor
  · rintro (rfl | ⟨g, h, ag, bh, hag, gbh⟩)
    · exact ⟨none, none, rfl, rfl, rfl, rfl⟩
    · exact ⟨some g, some h, congrArg some ag, congrArg some bh,
        congrArg some hag, congrArg some gbh⟩
  · rintro ⟨g, h, ag, bh, hag, gbh⟩
    cases g with
    | none => exact .inl (Option.some.inj ag)
    | some g =>
      cases h with
      | none => exact .inl (Option.some.inj bh).symm
      | some h => exact .inr ⟨g, h, Option.some.inj ag, Option.some.inj bh,
          Option.some.inj hag, Option.some.inj gbh⟩

/-- For a monoid the two equations with internal witnesses already
cover the reflexive case, using its own identity. -/
theorem n_internal {e : S} (he : IdOn e) (a b : S) :
    N a b ↔ ∃ g h : S, a * g = g * b ∧ b * h = h * a ∧
      h * a * g = b ∧ g * b * h = a := by
  constructor
  · rintro (rfl | hw)
    · exact ⟨e, e, (he a).2.trans (he a).1.symm, (he a).2.trans (he a).1.symm,
        by rw [(he a).1, (he a).2], by rw [(he a).1, (he a).2]⟩
    · exact hw
  · exact Or.inr

private theorem n_of_conjugators {a b g h e : S} (ae : a * e = a) (be : b * e = b)
    (gh : g * h = e) (hg : h * g = e) (hag : h * a * g = b) (gbh : g * b * h = a) :
    N a b := by
  refine .inr ⟨g, h, ?_, ?_, hag, gbh⟩
  · rw [← gbh, assoc, hg, assoc, be]
  · rw [← hag, assoc, gh, assoc, ae]

theorem u_n {a b : S} (h : U a b) : N a b := by
  rcases h with rfl | ⟨e, g, u, he, gu, ug, uag, gbu⟩
  · exact .inl rfl
  exact n_of_conjugators (he a).2 (he b).2 gu ug uag gbu

theorem n_pstar {a b : S} (h : N a b) : PStar a b := by
  rcases h with rfl | ⟨g, u, _, bu, uag, gbu⟩
  · exact .refl
  have vw : (b * u) * g = b := by rw [bu, uag]
  exact vw ▸ (PStar.step (u := g) (v := b * u) .refl (by rw [← assoc, gbu]) : PStar a (b * u * g))

theorem g_n {a b : S} (h : G a b) : N a b := by
  rcases h with rfl | ⟨K, pa, pb, u, g, _, _, ug, gu, w⟩
  · exact .inl rfl
  refine n_of_conjugators (K.ident pa).2 (K.ident pb).2 gu ug w ?_
  rw [← w, ← assoc, ← assoc, gu, (K.ident pa).1, assoc, gu, (K.ident pa).2]

end Jack
