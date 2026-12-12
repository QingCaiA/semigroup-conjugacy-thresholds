import Conjugacy.TraceDefs

/-! Trace conjugacy in finite semigroups, and its restriction to subgroups.
All arguments are internal to the carrier. In particular we never need
an extra identity to express a positive power. -/

namespace Jack

variable {S : Type} [SG S]

theorem power_comm (a : S) (n : Nat) : a * posPower a n = posPower a n * a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [posPower, ← assoc, ih]

theorem power_add (a : S) (i j : Nat) :
    posPower a i * posPower a j = posPower a (i + j + 1) := by
  induction j with
  | zero => rfl
  | succ j ih => change posPower a i * (posPower a j * a) = _; rw [← assoc, ih]; rfl

private theorem power_power (a : S) (k i : Nat) :
    posPower (posPower a k) i = posPower a (i + k * (i + 1)) := by
  induction i with
  | zero => simp [posPower]
  | succ i ih =>
    rw [posPower, ih, power_add, Nat.mul_succ k (i + 1)]
    congr 1
    omega

private theorem fixed_power {x y : S} (h : x * y = x) (n : Nat) :
    x * posPower y n = x := by
  induction n with
  | zero => exact h
  | succ n ih => rw [posPower, ← assoc, ih, h]

private theorem idem_power {x : S} (h : x * x = x) (n : Nat) :
    posPower x n = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [posPower, ih, h]

theorem IdemPower.unique {a e f : S} (pe : IdemPower a e) (pf : IdemPower a f) :
    e = f := by
  obtain ⟨⟨i, rfl⟩, hi⟩ := pe
  obtain ⟨⟨j, rfl⟩, hj⟩ := pf
  calc
    _ = posPower (posPower a i) j := (idem_power hi _).symm
    _ = posPower (posPower a j) i := by
      rw [power_power, power_power, Nat.mul_succ, Nat.mul_succ, Nat.mul_comm i j]
      congr 1
      omega
    _ = _ := idem_power hj _

private theorem repeat_power {n : Nat} (hs : AtMost S n) (a : S) :
    ∃ i j, i < j ∧ posPower a i = posPower a j := by
  apply Classical.byContradiction
  intro no
  have hd : ((List.range (n + 1)).map (posPower a)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.nodup_range.imp
    intro i j hij w
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact no ⟨i, j, h, w⟩
    · exact no ⟨j, i, h, w.symm⟩
  have ht := hs _ hd
  simp at ht
  omega

/-- From a repetition a^(i+1) t = a^(i+1), the power t^(i+1)
is idempotent, since it also ends with at least i+1 factors a. -/
theorem idem_exists {n : Nat} (hs : AtMost S n) (a : S) : ∃ e, IdemPower a e := by
  obtain ⟨i, j, hlt, h⟩ := repeat_power hs a
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have fix : posPower a i * posPower a k = posPower a i := by rw [power_add, ← h]
  have later (r : Nat) : posPower a (i+r) * posPower a k = posPower a (i+r) := by
    induction r with
    | zero => exact fix
    | succ r ih => change posPower a (i+r) * a * posPower a k = posPower a (i+r) * a
                   rw [assoc, power_comm a k, ← assoc, ih]
  refine ⟨posPower (posPower a k) i, ⟨_, (power_power a k i).symm⟩, ?_⟩
  apply fixed_power
  rw [power_power]
  exact later _

theorem Tr.refl {n : Nat} (hs : AtMost S n) (a : S) : Tr a a := by
  obtain ⟨e, he⟩ := idem_exists hs a
  have ec : a * e = e * a := by
    obtain ⟨i, rfl⟩ := he.1
    exact power_comm _ _
  refine ⟨e, e, e, e, he, he, ?_, ?_, he.2, he.2, ?_⟩
  · rw [he.2, he.2]
  · rw [he.2, he.2]
  · rw [← assoc, he.2, assoc, ec, ← assoc, he.2]

theorem Tr.trans {a b c : S} (h₁ : Tr a b) (h₂ : Tr b c) : Tr a c := by
  obtain ⟨e, f, g, h, pe, pf, ghg, hgh, hg, gh, hab⟩ := h₁
  obtain ⟨f', d, k, l, pf', pd, klk, lkl, lk, kl, hbc⟩ := h₂
  have heq : f' = f := pf'.unique pf
  rw [heq] at lk hbc
  have kf : k * f = k := by rw [← lk, ← assoc, klk]
  have hf : h * f = h := by rw [← gh, ← assoc, hgh]
  have dk : d * k = k := by rw [← kl, klk]
  have eh : e * h = h := by rw [← hg, hgh]
  have kd : (k * g) * (h * l) = d := by rw [assoc, ← assoc g, gh, ← assoc, kf, kl]
  have he : (h * l) * (k * g) = e := by rw [assoc, ← assoc l, lk, ← assoc, hf, hg]
  refine ⟨e, d, k * g, h * l, pe, pd, ?_, ?_, he, kd, ?_⟩
  · rw [kd, ← assoc, dk]
  · rw [he, ← assoc, eh]
  · rw [assoc k g, ← assoc _ h, assoc k, hab, hbc]

private theorem rotated_power (u v : S) (i : Nat) :
    v * posPower (u * v) i * u = posPower (v * u) (i + 1) := by
  induction i with
  | zero => simp only [posPower, assoc]
  | succ i ih =>
    change v * (posPower (u * v) i * (u * v)) * u = posPower (v * u) (i + 1) * (v * u)
    rw [← ih]
    simp only [assoc]

/-- A swap uv ↦ vu rotates an idempotent power of uv to one of vu. -/
theorem primary_tr {n : Nat} (hs : AtMost S n) (u v : S) : Tr (u * v) (v * u) := by
  obtain ⟨e, pe⟩ := idem_exists hs (u * v)
  obtain ⟨i, hi⟩ := pe.1
  let t := posPower (u * v) (i + i)
  have ta : t * (u * v) = e := by
    change posPower (u * v) (i + i + 1) = e
    rw [← power_add, hi, pe.2]
  let g := v * e
  let h := e * t * u
  have ge : g * e = g := by unfold g; rw [assoc, pe.2]
  have eh : e * h = h := by unfold h; rw [← assoc, ← assoc, pe.2]
  have hg : h * g = e := by
    unfold g h
    rw [← assoc, assoc _ u v, assoc e t, ta, pe.2, pe.2]
  have ghg : g * h * g = g := by rw [assoc, hg, ge]
  have pf : IdemPower (v * u) (g * h) := by
    refine ⟨⟨i + (i + i) + 1 + 1, ?_⟩, by rw [← assoc, ghg]⟩
    rw [← rotated_power, ← power_add, hi]
    change v * (e * t) * u = g * (e * t * u)
    rw [← assoc, ← assoc, ← assoc, ge]
  have ah : (u * v) * h = h * (v * u) := by
    have ae : (u * v) * e = e * (u * v) := by rw [← hi, power_comm]
    unfold h t
    rw [← assoc, ← assoc, ae, assoc e (u * v) (posPower _ _), power_comm]
    simp only [assoc]
  refine ⟨e, g * h, g, h, pe, pf, ghg, by rw [hg, eh], hg, rfl, ?_⟩
  rw [← assoc g e, ge, assoc g (u * v) h, ah, ← assoc g h]

theorem pstar_tr_all {n : Nat} (hs : AtMost S n) {a b : S} (h : PStar a b) : Tr a b := by
  induction h with
  | refl => exact Tr.refl hs a
  | step _ eq ih => subst_vars; exact ih.trans (primary_tr hs _ _)

theorem pstar_tr {n : Nat} (hs : AtMost S n) (K : Subgroup S) {a b : S}
    (_ha : K.mem a) (_hb : K.mem b) (h : PStar a b) : Tr a b :=
  pstar_tr_all hs h

theorem g_pstar {a b : S} (h : G a b) : PStar a b := by
  rcases h with rfl | ⟨K, ha, _, g, u, _, _, _, ug, w⟩
  · exact .refl
  rw [← w, assoc]
  exact .step .refl (by rw [assoc, ug, (K.ident ha).2])

theorem g_tr {n : Nat} (hs : AtMost S n) {a b : S} (h : G a b) : Tr a b :=
  pstar_tr_all hs (g_pstar h)

/-- Units in the local monoid with identity e. -/
def UnitAt (e x : S) : Prop :=
  e * x = x ∧ x * e = x ∧ ∃ y, e * y = y ∧ y * e = y ∧ x * y = e ∧ y * x = e

def localGroup (e : S) (he : e * e = e) : Subgroup S where
  mem := UnitAt e
  e := e
  one := ⟨he, he, e, he, he, he, he⟩
  mul := by
    rintro x y ⟨ex, xe, u, eu, ue, xu, ux⟩ ⟨ey, ye, v, ev, ve, yv, vy⟩
    refine ⟨?_, ?_, v * u, ?_, ?_, ?_, ?_⟩
    · rw [← assoc, ex]
    · rw [assoc, ye]
    · rw [← assoc, ev]
    · rw [assoc, ue]
    · rw [assoc, ← assoc y, yv, eu, xu]
    · rw [assoc, ← assoc u, ux, ey, vy]
  ident := fun h => ⟨h.1, h.2.1⟩
  inv := by
    rintro x ⟨ex, xe, u, eu, ue, xu, ux⟩
    exact ⟨u, ⟨eu, ue, x, ex, xe, ux, xu⟩, xu, ux⟩

theorem Subgroup.unitAt (K : Subgroup S) {x : S} (hx : K.mem x) : UnitAt K.e x := by
  obtain ⟨u, hu, xu, ux⟩ := K.inv hx
  exact ⟨(K.ident hx).1, (K.ident hx).2, u, (K.ident hu).1, (K.ident hu).2, xu, ux⟩

theorem Subgroup.idem_eq (K : Subgroup S) {x e : S} (hx : K.mem x)
    (pe : IdemPower x e) : e = K.e := by
  have he : K.mem e := by
    obtain ⟨i, rfl⟩ := pe.1
    clear pe
    induction i with
    | zero => exact hx
    | succ _ ih => exact K.mul ih hx
  obtain ⟨u, _, _, ue⟩ := K.inv he
  calc
    e = u * e * e := by rw [ue, (K.ident he).1]
    _ = K.e := by rw [assoc, pe.2, ue]

/-- The given subgroup need not contain the trace witnesses. They lie
in the larger group of all units at its identity. -/
theorem tr_group (K : Subgroup S) {a b : S} (ha : K.mem a) (hb : K.mem b)
    (h : Tr a b) : G a b := by
  obtain ⟨e, f, x, y, pe, pf, xyx, yxy, yx, xy, w⟩ := h
  rw [K.idem_eq ha pe] at yx w
  rw [K.idem_eq hb pf, (K.ident ha).1, (K.ident hb).1] at w
  rw [K.idem_eq hb pf] at xy
  have ex : K.e * x = x := by rw [← xy, xyx]
  have xe : x * K.e = x := by rw [← yx, ← assoc, xyx]
  have ey : K.e * y = y := by rw [← yx, yxy]
  have ye : y * K.e = y := by rw [← xy, ← assoc, yxy]
  exact .inr ⟨localGroup K.e (K.ident K.one).1, K.unitAt ha, K.unitAt hb, x, y,
    ⟨ex, xe, y, ey, ye, xy, yx⟩, ⟨ey, ye, x, ex, xe, yx, xy⟩, xy, yx, w⟩

end Jack
