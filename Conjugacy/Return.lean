import Conjugacy.Basic

namespace Jack

/-- If x exchanges a and b on the left, and x² fixes a on the right,
then right multiplication by x cannot leave the pair and return.
Otherwise the two intermediate elements would require a seventh slot. -/
theorem square_return {S : Type} [SG S] (hs : AtMost S 6) (a b : S)
    (ab : a ≠ b) (hab : H a b) (sq : a*a ≠ a)
    (lowR : ∀ z, a*a*z ≠ a) (lowL : ∀ z, z*(a*a) ≠ a)
    (left : ∀ x, (x*a=a ↔ x*b=b) ∧ (x*a=b ↔ x*b=a))
    (right : ∀ x, (a*x=a ↔ b*x=b) ∧ (a*x=b ↔ b*x=a)) :
    ∀ x, x*a=b → a*(x*x)=a → a*x=a ∨ a*x=b := by
  intro x xa axx
  apply Classical.byContradiction
  intro away
  obtain ⟨_, _, ⟨r, ar⟩, ⟨s, bs⟩⟩ := hab.resolve_left ab
  have xb : x*b = a := (left x).2.mp xa
  have xxa : x*x*a = a := by rw [assoc, xa, xb]
  have retA : a*x*x = a := by rw [assoc, axx]
  have retB : b*x*x = b := by rw [assoc, (right _).1.mp axx]
  have bxaway : ¬ (b*x=a ∨ b*x=b) := by
    rintro (h | h)
    · exact away (.inr ((right x).2.mpr h))
    · exact away (.inl ((right x).1.mpr h))
  have lowRb (z : S) : a*a*z ≠ b := by
    intro h
    exact lowR (z*s) (by rw [← assoc, h, bs])
  have aab : a*a ≠ b := by
    intro h
    exact lowL x (by rw [h, xb])
  have na : a*b ≠ a := by
    intro h
    exact lowR r (by rw [assoc, ar, h])
  have nb : a*b ≠ b := by
    intro h
    exact lowRb r (by rw [assoc, ar, h])
  have ma : b*b ≠ a := by
    intro h
    exact nb (by rw [← xb, assoc, h, xa])
  have mb : b*b ≠ b := by
    intro h
    exact na (by calc
      a*b = x * (b*b) := by rw [← assoc, xb]
      _ = a := by rw [h, xb])
  have axa : a*x*a = a*b := by rw [assoc, xa]
  have bxa : b*x*a = b*b := by rw [assoc, xa]
  have nd : [a,b,a*a,x,x*x,a*x,b*x].Nodup := by
    have := lowR a
    have := lowR x
    have := lowRb a
    have := lowRb x
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    grind (splits := 30) only
  have t := hs _ nd
  simp at t

end Jack
