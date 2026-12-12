import Conjugacy.Basic

/-! Synchronizing the left and right actions on a two-element class. -/

namespace Jack

variable {S : Type} [SG S]

theorem sync_actions (a b : S) (ab : a ≠ b)
    (small : ∀ x y z w : S,
      (x*a = a ∨ x*a = b ∨ a*x = a ∨ a*x = b) →
      (y*a = a ∨ y*a = b ∨ a*y = a ∨ a*y = b) →
      (z*a = a ∨ z*a = b ∨ a*z = a ∨ a*z = b) →
      (w*a = a ∨ w*a = b ∨ a*w = a ∨ a*w = b) →
      ¬ [x,y,z,w].Nodup)
    (lx : ∃ x, x*a = b) (ry : ∃ y, a*y = b)
    (left : ∀ x, (x*a = a ↔ x*b = b) ∧ (x*a = b ↔ x*b = a))
    (right : ∀ x, (a*x = a ↔ b*x = b) ∧ (a*x = b ↔ b*x = a))
    (sqR : ∀ x, x*a = b → a*(x*x) = a → a*x = a ∨ a*x = b) :
    ∀ t, (t*a = a ↔ a*t = a) ∧ (t*a = b ↔ a*t = b) := by
  obtain ⟨x, hx⟩ := lx
  obtain ⟨y, hy⟩ := ry
  have hxb := (left x).2.mp hx
  have hyb := (right y).2.mp hy
  have hxx : x*x*a = a := by rw [assoc, hx, hxb]
  have hyy : a*(y*y) = a := by rw [← assoc, hy, hyb]
  -- If s swaps on the left but fixes on the right, then s and its
  -- square already account for two actors fixing on the right.
  -- Thus y is the only right swap, and y² has to be s or s².
  have noLR (s : S) (hs : s*a = b) (hsa : a*s = a) : False := by
    have hs2 : s*s*a = a := by rw [assoc, hs, (left s).2.mp hs]
    have hs2' : a*(s*s) = a := by rw [← assoc, hsa, hsa]
    have hys : a*(y*s) = b := by rw [← assoc, hy, (right s).1.mp hsa]
    have h1 := small s (s*s) y (y*s) (.inr (.inl hs)) (.inl hs2)
      (.inr (.inr (.inr hy))) (.inr (.inr (.inr hys)))
    have h2 := small s (s*s) y (y*y) (.inr (.inl hs)) (.inl hs2)
      (.inr (.inr (.inr hy))) (.inr (.inr (.inl hyy)))
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil] at h1 h2
    have eq : y*s = y := by grind
    have h3 : y*y*b = y*y*a := by rw [← hs, ← assoc, assoc y y s, eq]
    have h4 := (left (y*y))
    grind
  have noRL (s : S) (hs : a*s = b) (hsa : s*a = a) : False := by
    have hs2 : a*(s*s) = a := by rw [← assoc, hs, (right s).2.mp hs]
    have hs2' : s*s*a = a := by rw [assoc, hsa, hsa]
    have hsx : s*x*a = b := by rw [assoc, hx, (left s).1.mp hsa]
    have h1 := small s (s*s) x (s*x) (.inr (.inr (.inr hs))) (.inl hs2')
      (.inr (.inl hx)) (.inr (.inl hsx))
    have h2 := small s (s*s) x (x*x) (.inr (.inr (.inr hs))) (.inl hs2')
      (.inr (.inl hx)) (.inl hxx)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil] at h1 h2
    have eq : s*x = x := by grind
    have h3 : b*(x*x) = a*(x*x) := by rw [← hs, assoc, ← assoc s x x, eq]
    have h4 := (right (x*x))
    grind
  -- A common swap exists. Crossed identifications between one swap
  -- and the other square would give one of the two mismatches.
  have common : ∃ s : S, s*a = b ∧ a*s = b := by
    have r := small x (x*x) y (y*y) (.inr (.inl hx)) (.inl hxx)
      (.inr (.inr (.inr hy))) (.inr (.inr (.inl hyy)))
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil] at r
    have h1 := noRL y hy
    have h2 := noLR x hx
    have h3 := sqR x hx
    exact ⟨x, hx, by grind⟩
  obtain ⟨s, hs, hs'⟩ := common
  have hsb := (left s).2.mp hs
  have hsb' := (right s).2.mp hs'
  have hs2 : s*s*a = a := by rw [assoc, hs, hsb]
  have hs2' : a*(s*s) = a := by rw [← assoc, hs', hsb']
  have hs2b := (left (s*s)).1.mp hs2
  have hs2b' := (right (s*s)).1.mp hs2'
  -- Multiplication by s toggles either action. Hence t and its
  -- toggle cannot both lie outside the pair s, s².
  intro t
  constructor
  · constructor
    · intro ht
      have ht' : s*t*a = b := by rw [assoc, ht, hs]
      have h := small s (s*s) t (s*t) (.inr (.inl hs)) (.inl hs2) (.inl ht) (.inr (.inl ht'))
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil] at h
      have u := assoc b s t
      grind
    · intro ht
      have ht' : a*(t*s) = b := by rw [← assoc, ht, hs']
      have h := small s (s*s) t (t*s) (.inr (.inl hs)) (.inl hs2)
        (.inr (.inr (.inl ht))) (.inr (.inr (.inr ht')))
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil] at h
      have u := assoc t s b
      grind
  · constructor
    · intro ht
      have ht' : s*t*a = a := by rw [assoc, ht, hsb]
      have h := small s (s*s) t (s*t) (.inr (.inl hs)) (.inl hs2) (.inr (.inl ht)) (.inl ht')
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil] at h
      have u := assoc b s t
      grind
    · intro ht
      have ht' : a*(t*s) = a := by rw [← assoc, ht, hsb']
      have h := small s (s*s) t (t*s) (.inr (.inl hs)) (.inl hs2)
        (.inr (.inr (.inr ht))) (.inr (.inr (.inl ht')))
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil] at h
      have u := assoc t s b
      grind

end Jack
