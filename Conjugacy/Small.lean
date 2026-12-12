import Conjugacy.Blocks
import Conjugacy.Sync
import Conjugacy.Return
import Conjugacy.Factor

namespace Jack
variable {S : Type} [SG S] {a b : S}

/-- One step further along each translating action still lands in the class. -/
private theorem translate (h : H a b) (ne : a ≠ b) (x : S) :
    (x*a=b → H b (x*b)) ∧ (a*x=b → H b (b*x)) := by
  obtain ⟨⟨l,hl⟩,⟨u,hu⟩,⟨r,hr⟩,⟨v,hv⟩⟩ := h.resolve_left ne
  constructor
  · intro z
    have hb : x*b=b*r := by
      calc
        _ = x*(a*r) := by rw [hr]
        _ = _ := by rw [← assoc,z]
    exact .inr ⟨⟨x,rfl⟩,⟨u,by rw [hb,← assoc,hu,hr]⟩,⟨r,hb.symm⟩,
      ⟨v,by rw [assoc,hv,z]⟩⟩
  · intro z
    have hb : b*x=l*b := by
      calc
        _ = l*a*x := by rw [hl]
        _ = _ := by rw [assoc,z]
    exact .inr ⟨⟨l,hb.symm⟩,⟨u,by rw [← assoc,hu,z]⟩,
      ⟨x,rfl⟩,⟨v,by rw [hb,assoc,hv,hl]⟩⟩

namespace Pair
variable (p : Pair a b)
include p

theorem only_two (hs : AtMost S 6) {t : S} (ht : H a t) : t=a ∨ t=b := by
  by_cases ta : t=a
  · exact .inl ta
  by_cases tb : t=b
  · exact .inr tb
  obtain ⟨x,y,hd,hx,hy⟩ := p.five
  obtain ⟨z,hz⟩ := (p.factors ht).1
  have dx := (p.disjoint (x:=x) (.inl (hx.symm ▸ p.h))).1
  have dy := (p.disjoint (x:=y) (.inl (.inl hy.symm))).1
  have tx : t ≠ x := fun w => dx (w ▸ ht)
  have ty : t ≠ y := fun w => dy (w ▸ ht)
  have ts : t ≠ a*a := fun w => p.outside (w ▸ ht)
  have dz : Acts a z := .inl (hz.symm ▸ ht)
  have tz : t ≠ z := fun w => (p.disjoint dz).1 (w ▸ ht)
  have f := p.fresh dz
  have l : [t,z,a,b,a*a,x,y].Nodup := by
    simp only [List.nodup_cons,List.mem_cons] at *
    grind
  exact False.elim (Nat.not_succ_le_self 6 (hs _ l))

theorem actions (hs : AtMost S 6) (x : S) :
    ((x*a=a ↔ x*b=b) ∧ (x*a=b ↔ x*b=a)) ∧
    ((a*x=a ↔ b*x=b) ∧ (a*x=b ↔ b*x=a)) := by
  obtain ⟨⟨l,hl⟩,⟨u,hu⟩,⟨r,hr⟩,⟨v,hv⟩⟩ := p.h.resolve_left p.ne
  have fixL : x*a=a ↔ x*b=b := by
    have := assoc x a r
    have := assoc x b v
    grind
  have fixR : a*x=a ↔ b*x=b := by
    have := assoc l a x
    have := assoc u b x
    grind
  have n := p.ne
  have t := translate p.h n x
  have s := translate p.h.symm (Ne.symm n) x
  refine ⟨⟨fixL,?_,?_⟩,⟨fixR,?_,?_⟩⟩
  · intro h
    have := p.only_two hs (p.h.trans (t.1 h))
    grind
  · intro h
    have := p.only_two hs (s.1 h)
    grind
  · intro h
    have := p.only_two hs (p.h.trans (t.2 h))
    grind
  · intro h
    have := p.only_two hs (s.2 h)
    grind

theorem sync (hs : AtMost S 6) :
    ∀ t, (t*a=a ↔ a*t=a) ∧ (t*a=b ↔ a*t=b) := by
  have l := fun x => (p.actions hs x).1
  have r := fun x => (p.actions hs x).2
  have ret := square_return hs a b p.ne p.h p.low.sq p.low.rt p.low.lt l r
  refine sync_actions a b p.ne ?_ (p.factors p.h).1 (p.factors p.h).2.2.1 l r ret
  have f (t : S) (h : t*a=a ∨ t*a=b ∨ a*t=a ∨ a*t=b) :
      a ≠ t ∧ b ≠ t ∧ a*a ≠ t := by
    apply p.fresh
    rcases h with h|h|h|h
    · exact .inl (.inl h.symm)
    · exact .inl (h.symm ▸ p.h)
    · exact .inr (.inl h.symm)
    · exact .inr (h.symm ▸ p.h)
  intro x y z w hx hy hz hw hd
  have h : [a,b,a*a,x,y,z,w].Nodup := by
    have := f x hx
    have := f y hy
    have := f z hz
    have := f w hw
    have := p.base
    simp only [List.nodup_cons,List.mem_cons] at *
    grind
  exact Nat.not_succ_le_self 6 (hs _ h)

/-- The primary class of a is a singleton. -/
theorem fixed (hs : AtMost S 6) {x y : S} (h : x*y=a) : y*x=a := by
  obtain ⟨c,hc⟩ := (p.factors p.h).1
  have sy := p.sync hs
  have ac := (sy c).2.mp hc
  have cb := (p.actions hs c).1.2.mp hc
  have bc := (p.actions hs c).2.2.mp ac
  have cc : c*c*a=a := by rw [assoc,hc,cb]
  have fc := p.fresh (x:=c) (.inl (hc.symm ▸ p.h))
  have fe := p.fresh (x:=c*c) (.inl (.inl cc.symm))
  have nd : [a,b,a*a,c,c*c].Nodup := by
    have := p.base
    have := p.ne
    simp only [List.nodup_cons,List.mem_cons] at *
    grind
  exact factor_fixed hs nd hc ac cb bc rfl p.low.rt p.low.lt sy h

theorem isolated (hs : AtMost S 6) {t : S} (pt : PStar a t) : t = a := by
  induction pt with
  | refl => rfl
  | step _ eq ih => exact p.fixed hs (eq.trans ih)

end Pair

theorem trace_small (hs : AtMost S 4) (a b : S) : (Tr a b ∧ H a b) ↔ G a b := by
  refine ⟨fun ⟨ht,h⟩ => ?_, fun g => ⟨g_tr hs g,subgroup_H g⟩⟩
  by_cases ne : a=b
  · exact .inl ne
  by_cases t : Together a b
  · obtain ⟨K,ha,hb⟩ := t
    exact tr_group K ha hb ht
  have p : Pair a b := ⟨ne,h,low_of_separate hs h t⟩
  obtain ⟨_,_,hd,_⟩ := p.five
  exact False.elim (Nat.not_succ_le_self 4 (hs _ hd))

theorem primary_small (hs : AtMost S 6) (a b : S) : (PStar a b ∧ H a b) ↔ G a b := by
  refine ⟨fun ⟨ht,h⟩ => ?_, fun g => ⟨g_pstar g,subgroup_H g⟩⟩
  by_cases ne : a=b
  · exact .inl ne
  by_cases t : Together a b
  · obtain ⟨K,ha,hb⟩ := t
    exact tr_group K ha hb (pstar_tr_all hs ht)
  have p : Pair a b := ⟨ne,h,low_of_separate hs h t⟩
  exact .inl (p.isolated hs ht).symm

end Jack
