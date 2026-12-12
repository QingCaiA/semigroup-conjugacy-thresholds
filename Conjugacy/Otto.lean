import Conjugacy.Basic

/-! Otto conjugacy in the semigroup itself, as in Jack §2. -/

namespace Jack

variable {S : Type} [SG S]

def O (a b : S) : Prop :=
  ∃ g h : S, a * g = g * b ∧ b * h = h * a

omit [SG S] in
private theorem two_cases (hs : AtMost S 2) {a b : S} (hne : a ≠ b) (x : S) :
    x = a ∨ x = b := by
  by_cases ha : x = a
  · exact .inl ha
  by_cases hb : x = b
  · exact .inr hb
  have h := hs [x,a,b] (by simp [hne, ha, hb])
  simp at h

/-- If there are only two elements, a nontrivial H-class leaves no room
for Otto witnesses between its distinct elements. -/
theorem otto_small (hs : AtMost S 2) (a b : S) : (O a b ∧ H a b) ↔ G a b := by
  by_cases h : a = b
  · subst b
    exact ⟨fun _ => .inl rfl, fun _ => ⟨⟨a, a, rfl, rfl⟩, .inl rfl⟩⟩
  have c := two_cases hs h
  constructor
  · rintro ⟨⟨g, k, hg, hk⟩, he | ⟨⟨s, hs'⟩, ⟨t, ht⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩⟩
    · exact .inl he
    · have cg := c g
      have ck := c k
      have cs := c s
      have ct := c t
      have cu := c u
      have cv := c v
      have aa := assoc a a b
      have bb := assoc b b a
      grind
  · rintro (he | ⟨K, ha, hb, g, k, _, _, hgk, hkg, hg⟩)
    · exact False.elim (h he)
    exfalso
    apply h
    rcases c g with eg | eg <;> subst g
    · rw [assoc, hgk, (K.ident ha).2] at hg
      exact hg
    · calc
        a = K.e * a * K.e := by rw [(K.ident ha).1, (K.ident ha).2]
        _ = k * b * a * (k * b) := by rw [hkg]
        _ = k * (b * a * k) * b := by simp only [assoc]
        _ = b := by rw [hg, hkg, (K.ident hb).1]

/-- The table from Jack's Example 4.8, with a zero adjoined to C₂. -/
inductive Three where
  | e | s | z
  deriving DecidableEq

namespace Three

def prod : Three → Three → Three
  | e, x => x
  | s, e => s
  | s, s => e
  | _, _ => z

instance : SG Three where
  mul := prod
  assoc x y w := by cases x <;> cases y <;> cases w <;> rfl

theorem size : Size Three 3 := by
  refine ⟨[e,s,z], by decide, rfl, ?_⟩
  intro x
  cases x <;> decide

theorem outside : ¬ G e s := by
  rintro (h | ⟨K, he, _, g, k, _, _, hgk, _, hg⟩)
  · cases h
  · have hge : g * e = g := by cases g <;> rfl
    have hKe : K.e = e := by
      have t := (K.ident he).1
      have h' : K.e * e = K.e := by cases K.e <;> rfl
      exact h'.symm.trans t
    rw [hge, hgk, hKe] at hg
    cases hg

end Three

open Three in
theorem otto_three : ∃ (S : Type) (_ : SG S), Size S 3 ∧
    ∃ a b : S, (O a b ∧ H a b) ∧ ¬ G a b :=
  ⟨Three, inferInstance, Three.size, e, s,
    ⟨⟨z, z, rfl, rfl⟩, .inr ⟨⟨s, rfl⟩, ⟨s, rfl⟩, ⟨s, rfl⟩, ⟨s, rfl⟩⟩⟩,
    Three.outside⟩

end Jack
