import HigherReconstruction.D5GeoParityComplex

/-!
The Bockstein is made from representatives downstairs, their lifts
and division of the differential by t. Well-definedness uses both
short exact sequences of terms, not a chosen section on cohomology.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Parity
universe u
variable {K : Type u} [Field K]
variable {C C' C'' : Complex K}
    {H H' J J' : Type u} [AddCommGroup H] [Module K H] [AddCommGroup H'] [Module K H']
    [AddCommGroup J] [Module K J] [AddCommGroup J'] [Module K J']

namespace Reduction
variable (s : Reduction C C') (A' : Classes C' H') (B : Classes C.flip J)

def Graph (a : H') (b : J) : Prop :=
  ∃ (w : C.U) (z : C'.Z) (v : C.flip.Z), s.r.f w = z.val ∧ C.d w = s.t.g v.val ∧
    A'.q z = a ∧ B.q v = b

theorem total (a : H') : ∃ b : J, s.Graph A' B a b := by
  obtain ⟨z,rfl⟩ := A'.onto a
  obtain ⟨w,hw⟩ := s.onto z.val
  have kd : s.r.g (C.d w) = 0 := by rw [← s.r.d,hw,LinearMap.mem_ker.mp z.property]
  obtain ⟨v,hv⟩ := (s.ker' _).mp kd
  have zv : C.e v = 0 := by
    apply s.inj
    rw [← s.t.e,hv,C.ed,map_zero]
  exact ⟨_,w,z,⟨v,zv⟩,hw,hv.symm,rfl,rfl⟩

variable {s A' B} {a a' : H'} {b b' : J}

theorem Graph.add (h : s.Graph A' B a b) (h' : s.Graph A' B a' b') :
    s.Graph A' B (a+a') (b+b') := by
  obtain ⟨w,z,v,hw,hv,rfl,rfl⟩ := h
  obtain ⟨w',z',v',hw',hv',rfl,rfl⟩ := h'
  exact ⟨w+w',z+z',v+v',by rw [map_add,hw,hw']; rfl,
    by rw [map_add,hv,hv']; exact (map_add _ _ _).symm,map_add _ _ _,map_add _ _ _⟩

theorem Graph.smul (h : s.Graph A' B a b) (c : K) :
    s.Graph A' B (c • a) (c • b) := by
  obtain ⟨w,z,v,hw,hv,rfl,rfl⟩ := h
  exact ⟨c • w,c • z,c • v,by rw [map_smul,hw]; rfl,
    by rw [map_smul,hv]; exact (map_smul s.t.g c v.val).symm,
    map_smul _ _ _,map_smul _ _ _⟩

theorem Graph.zero (h : s.Graph A' B 0 b) : b=0 := by
  obtain ⟨w,z,v,hw,hv,hz,rfl⟩ := h
  obtain ⟨y,hy⟩ := (A'.zero z).mp hz
  obtain ⟨u,rfl⟩ := s.onto' y
  rw [s.r.e] at hy
  obtain ⟨x,hx⟩ := (s.ker (w-C.e u)).mp (by rw [map_sub,hw,hy,sub_self])
  apply (B.zero v).mpr
  refine ⟨x,s.inj' ?_⟩
  change s.t.g (C.d x) = s.t.g v.val
  rw [← s.t.d,hx,map_sub,C.de,sub_zero,hv]

theorem Graph.unique (h : s.Graph A' B a b) (h' : s.Graph A' B a b') :
    b=b' := by
  have r := h.add (h'.smul (-1))
  rw [neg_one_smul,neg_one_smul,add_neg_cancel] at r
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact r.zero)

variable (s A' B)

def connecting : H' →ₗ[K] J where
  toFun a := (s.total A' B a).choose
  map_add' a a' := Graph.unique (s.total A' B (a+a')).choose_spec
    ((s.total A' B a).choose_spec.add (s.total A' B a').choose_spec)
  map_smul' c a := Graph.unique (s.total A' B (c • a)).choose_spec
    ((s.total A' B a).choose_spec.smul c)

theorem connects (x : H') : s.Graph A' B x (s.connecting A' B x) :=
  (s.total A' B x).choose_spec

theorem connects_iff (x : H') (y : J) :
    s.Graph A' B x y ↔ s.connecting A' B x=y :=
  ⟨fun h => (s.connects A' B x).unique h,fun h => h ▸ s.connects A' B x⟩

end Reduction

end Parity
end HigherReconstruction.D5Contact.Formal.Geometry
