import HigherReconstruction.HHBCKConeIn

/-! If two maps agree after precomposition by a quasi-isomorphism,
their difference factors through its acyclic cone. Passing to the cone
of this factor provides an actual common post-denominator. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK.Closed
open CategoryTheory
universe u
variable {k A R Q : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
    {M : Model k A R} {P : DGSide M Q} {X Y Z : Obj P}
    (s : Closed Z X) (f g : Closed X Y)

theorem factors (h : asClass s ≫ asClass f = asClass s ≫ asClass g) :
    ∃ b : Closed s.coneObj Y, ∀ x, b.f (x,(0:Z.V)) = f.f x - g.f x := by
  change asClass (s.comp f) = asClass (s.comp g) at h
  obtain ⟨a,ha,e⟩ := (class_eq_iff _ _).mp h
  let B := (f.f-g.f).comp (LinearMap.fst k X.V Z.V) + a.comp (LinearMap.snd k X.V Z.V)
  have hg : s.cone.GrMap Y.dg 0 B := by
    constructor
    · intro z q
      change f.f (X.dg.action.act q z.1) - g.f (X.dg.action.act q z.1) +
        a (Z.dg.action.act q z.2) = Y.dg.action.act q (f.f z.1 - g.f z.1 + a z.2)
      rw [f.graded.1,g.graded.1,ha.1,map_add,map_sub]
    · intro i z hz
      refine Submodule.add_mem _ (Submodule.sub_mem _ (f.graded.2 i _ hz.1)
        (g.graded.2 i _ hz.1)) ?_
      have h := ha.2 (i+1) z.2 hz.2
      rwa [show i+1+(-1)=i+0 by omega] at h
  have hc (z : X.V × Z.V) : Y.dg.δ (B z) = B (s.cone.δ z) := by
    have he := e z.2
    change f.f (s.f z.2) - g.f (s.f z.2) = Y.dg.δ (a z.2) + a (Z.dg.δ z.2) at he
    change Y.dg.δ (f.f z.1-g.f z.1+a z.2) =
      f.f (X.dg.δ z.1 + s.f z.2) - g.f (X.dg.δ z.1 + s.f z.2) + a (-Z.dg.δ z.2)
    rw [map_add,map_sub,f.chain,g.chain,map_add,map_add,map_neg]
    rw [show g.f (s.f z.2) = f.f (s.f z.2) - (Y.dg.δ (a z.2) + a (Z.dg.δ z.2)) by
      rw [← he,sub_sub_cancel]]
    abel
  refine ⟨⟨B,hg,hc⟩,fun x => ?_⟩
  change f.f x - g.f x + a 0 = _
  rw [map_zero,add_zero]

theorem equalize (hs : quasi P (asClass s))
    (h : asClass s ≫ asClass f = asClass s ≫ asClass g) :
    ∃ (W : Obj P) (t : Y ⟶ W), quasi P t ∧ asClass f ≫ t = asClass g ≫ t := by
  obtain ⟨b,hb⟩ := s.factors f g h
  refine ⟨b.coneObj,asClass b.coneIn,b.coneIn_quasi (s.cone_acyclic hs),?_⟩
  change asClass (f.comp b.coneIn) = asClass (g.comp b.coneIn)
  apply (class_eq_iff _ _).mpr
  refine ⟨(0 : X.V →ₗ[k] Y.V).prod ((LinearMap.id : X.V →ₗ[k] X.V).prod
    (0 : X.V →ₗ[k] Z.V)),⟨fun x q => ?_,fun i x hx => ?_⟩,fun x => ?_⟩
  · change ((0:Y.V),(X.dg.action.act q x,(0:Z.V))) =
      (Y.dg.action.act q 0,(X.dg.action.act q x,Z.dg.action.act q 0))
    rw [map_zero,map_zero]
  · refine ⟨Submodule.zero_mem _,?_,Submodule.zero_mem _⟩
    change x ∈ X.dg.weight (i+(-1)+1)
    rw [show i+(-1)+1=i by omega]
    exact hx
  · change (f.f x-g.f x,((0:X.V)-0,(0:Z.V)-0)) =
      (Y.dg.δ 0 + b.f (x,(0:Z.V)) + 0,
        (-(X.dg.δ x+s.f 0)+X.dg.δ x,-(-Z.dg.δ 0)+0))
    simp only [map_zero,hb,zero_add,add_zero,neg_add_cancel,neg_zero,sub_zero]

#print axioms factors
#print axioms equalize
end HigherReconstruction.HHBarMap.LiteralK.Closed
end
