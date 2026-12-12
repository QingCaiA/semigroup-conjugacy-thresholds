import Conjugacy.Reverse

namespace Jack
variable {S : Type} [SG S] {a b c : S}

theorem H.symm (h : H a b) : H b a := by
  rcases h with rfl | ⟨x,y,z,w⟩
  · exact .inl rfl
  · exact .inr ⟨y,x,w,z⟩

theorem H.trans (h : H a b) (k : H b c) : H a c := by
  rcases h with rfl | ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,⟨w,hw⟩⟩
  · exact k
  rcases k with rfl | ⟨⟨i,hi⟩,⟨j,hj⟩,⟨r,hr⟩,⟨s,hs⟩⟩
  · exact .inr ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,⟨w,hw⟩⟩
  exact .inr ⟨⟨i*x, by rw [assoc,hx,hi]⟩,⟨y*j,by rw [assoc,hj,hy]⟩,
    ⟨z*r,by rw [← assoc,hz,hr]⟩,⟨s*w,by rw [← assoc,hs,hw]⟩⟩

theorem U.symm (h : U a b) : U b a := by
  rcases h with rfl | ⟨e,u,v,i,r,s,p,q⟩
  · exact .inl rfl
  · exact .inr ⟨e,v,u,i,s,r,q,p⟩

theorem U.trans (h : U a b) (k : U b c) : U a c := by
  rcases h with rfl | ⟨e,u,v,i,r,s,p,q⟩
  · exact k
  rcases k with rfl | ⟨f,x,y,j,t,l,m,n⟩
  · exact .inr ⟨e,u,v,i,r,s,p,q⟩
  have ef : e = f := (j e).2.symm.trans (i f).1
  cases ef
  refine .inr ⟨e,u*x,y*v,i,?_,?_,?_,?_⟩
  · rw [assoc, ← assoc x,t,(i v).1,r]
  · rw [assoc, ← assoc v,s,(i x).1,l]
  · rw [assoc y v, ← assoc _ u, assoc y _ u, p,m]
  · rw [assoc u x, ← assoc _ y, assoc u _ y, n,q]

theorem U_H_equiv : Equivalence (fun a b : S => U a b ∧ H a b) :=
  ⟨fun _ => ⟨.inl rfl,.inl rfl⟩, fun h => ⟨U.symm h.1,H.symm h.2⟩,
    fun h k => ⟨U.trans h.1 k.1,H.trans h.2 k.2⟩⟩

theorem group_iff {K : Subgroup S} (hall : ∀ x, K.mem x) (a b : S) :
    (U a b ∧ H a b) ↔ G a b := by
  have i : IdOn K.e := fun x => K.ident (hall x)
  constructor
  · rintro ⟨(rfl | ⟨e,u,v,j,r,s,p,_⟩),_⟩
    · exact .inl rfl
    · have eq : e = K.e := (i e).2.symm.trans (j K.e).1
      exact .inr ⟨K,hall _,hall _,v,u,hall _,hall _,s.trans eq,r.trans eq,p⟩
  intro h
  refine ⟨?_,subgroup_H h⟩
  rcases h with rfl | ⟨L,pa,_,g,u,_,_,r,s,p⟩
  · exact .inl rfl
  obtain ⟨z,_,_,ze⟩ := K.inv (hall L.e)
  have eq : L.e = K.e := by
    have t := congrArg (fun x => z * x) (L.ident L.one).1
    simpa only [← assoc,ze,(i L.e).1] using t
  refine .inr ⟨L.e,u,g,eq.symm ▸ i,s,r,p,?_⟩
  rw [← p,← assoc,← assoc,s,(L.ident pa).1,assoc,s,(L.ident pa).2]

end Jack
