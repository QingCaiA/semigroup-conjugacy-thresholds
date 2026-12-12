import Conjugacy.TraceDefs

namespace Jack

/-- With at most one element outside the five named ones, a factorization
of a can be reversed. The argument does not assume c³ = c. -/
theorem factor_fixed {S : Type} [SG S] (hs : AtMost S 6) {a b c e : S}
    (nd : [a,b,a*a,c,e].Nodup) (ca : c*a=b) (ac : a*c=b)
    (cb : c*b=a) (bc : b*c=a) (cc : c*c=e)
    (lowR : ∀ x, a*a*x ≠ a) (lowL : ∀ x, x*(a*a) ≠ a)
    (sync : ∀ t, (t*a=a ↔ a*t=a) ∧ (t*a=b ↔ a*t=b))
    {x y : S} (h : x*y=a) : y*x=a := by
  have split (p q : S) : p ∈ [a,b,a*a,c,e] ∨ q ∈ [a,b,a*a,c,e] ∨ p = q := by
    by_cases hp : p ∈ [a,b,a*a,c,e]
    · exact .inl hp
    by_cases hq : q ∈ [a,b,a*a,c,e]
    · exact .inr (.inl hq)
    apply Or.inr
    apply Or.inr
    apply Classical.byContradiction
    intro ne
    have t := hs (p :: q :: [a,b,a*a,c,e]) (List.nodup_cons.mpr
      ⟨by simp [ne, hp], List.nodup_cons.mpr ⟨hq, nd⟩⟩)
    simp at t
  have facts := nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, or_false, not_or, and_true] at facts
  have ab : a ≠ b := facts.1.1
  have aa : a ≠ a*a := facts.1.2.1
  have ae : a ≠ e := facts.1.2.2.2
  have be : b ≠ e := facts.2.1.2.2
  have ec : e*c=c*e := by rw [← cc, assoc]
  have eca : e*c*a=b := by rw [assoc, ca, ← cc, assoc, cb, ca]
  have nea : e*c ≠ a := by
    intro u
    rw [u] at eca
    exact lowR c (by rw [eca, bc])
  have neb : e*c ≠ b := by
    intro u
    rw [u] at eca
    exact aa (by calc
      a = c * (b*a) := by rw [eca, cb]
      _ = a*a := by rw [← assoc, cb])
  have comm : a*a*c = c*(a*a) := by
    rw [assoc, ac, ← assoc, ca]
    rw [← ac, assoc, ca, ac]
  -- Only a, b and possibly the sixth element can reach a or b via c.
  have narrow (t : S) (ht : t ∈ [a,b,a*a,c,e])
      (htc : t*c=a ∨ t*c=b ∨ c*t=a ∨ c*t=b) : t = a ∨ t = b := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
    · have neg : a*a*c ≠ b := fun hh => lowR (c*c) (by rw [← assoc, hh, bc])
      rw [← comm] at htc
      exact False.elim (by rcases htc with i | i | i | i
                           · exact lowR c i
                           · exact neg i
                           · exact lowR c i
                           · exact neg i)
    · rw [cc] at htc
      exact False.elim (by rcases htc with i | i | i | i
                           · exact ae i.symm
                           · exact be i.symm
                           · exact ae i.symm
                           · exact be i.symm)
    · rw [← ec] at htc
      exact False.elim (by rcases htc with i | i | i | i
                           · exact nea i
                           · exact neb i
                           · exact nea i
                           · exact neb i)
  have viaC (t : S) : t*c=a ↔ c*t=a := by
    constructor
    · intro u
      have v : c*t*c=b := by rw [assoc, u, ca]
      rcases split t (c*t) with i | i | i
      · rcases narrow t i (.inl u) with rfl | rfl
        · exact False.elim (ab (u.symm.trans ac))
        · exact cb
      · rcases narrow (c*t) i (.inr (.inl v)) with j | j
        · exact j
        · rw [j, bc] at v
          exact False.elim (ab v)
      · rw [← i] at v
        exact False.elim (ab (u.symm.trans v))
    · intro u
      have v : c*(t*c)=b := by rw [← assoc, u, ac]
      rcases split t (t*c) with i | i | i
      · rcases narrow t i (.inr (.inr (.inl u))) with rfl | rfl
        · exact False.elim (ab (u.symm.trans ca))
        · exact bc
      · rcases narrow (t*c) i (.inr (.inr (.inr v))) with j | j
        · exact j
        · rw [j, cb] at v
          exact False.elim (ab v)
      · rw [← i] at v
        exact False.elim (ab (u.symm.trans v))
  have viaE (t : S) : t*e=a ↔ e*t=a := by
    rw [← cc, ← assoc t, assoc c c, viaC (t*c), ← assoc c t, viaC (c*t)]
  have viaB (t : S) : t*b=a ↔ b*t=a := by
    constructor
    · intro u
      have v : t*a=b := by rw [← bc, ← assoc, u, ac]
      rw [← ca, assoc, (sync t).2.mp v, cb]
    · intro u
      have v : a*t=b := by rw [← cb, assoc, u, ca]
      rw [← ac, ← assoc, (sync t).2.mpr v, bc]
  rcases split x y with i | i | i
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at i
    rcases i with rfl | rfl | rfl | rfl | rfl
    · exact (sync y).1.mpr h
    · exact (viaB y).mpr h
    · exact False.elim (lowR y h)
    · exact (viaC y).mpr h
    · exact (viaE y).mpr h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at i
    rcases i with rfl | rfl | rfl | rfl | rfl
    · exact (sync x).1.mp h
    · exact (viaB x).mp h
    · exact False.elim (lowL x h)
    · exact (viaC x).mp h
    · exact (viaE x).mp h
  · rw [i] at h ⊢
    exact h

end Jack
