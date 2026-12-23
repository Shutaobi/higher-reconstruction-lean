import HigherReconstruction.PeifferNCCRInput

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.NoRollStagePC
open HHPrimitive HHBarMap HHBarMap.DGSide COS Periodic
open PeifferLinear PeifferBridge TwoTerm ResidueDual IsLocalRing
universe u

variable {k Λ D : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]

set_option maxHeartbeats 800000 in
/-- The original beta and the left action of the given kernel coefficient. -/
theorem finiteMinusOfOriginalCoefficient53
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
    (P : ResidueDual.Parameter k W.words.fragment.H0 D)
    (s : (balanced W).Choice) (p : Coefficients (balanced W) s P.actions)
    (h : HHSemi.Presents (presentation W)) :
    Module.Finite W.words.fragment.H0 (h.Graded (-1)) := by
  letI := h.leftModule (-1)
  letI : Module.Finite (O k) (Omega k D) := ResidueDual.Parameter.omega_finite P
  let f := p.e.symm.trans (beta W)
  refine ResidueDual.finite_of_cover P.g f.toLinearMap.toAddMonoidHom f.surjective ?_
  intro o v
  obtain ⟨x,rfl⟩ := p.e.surjective v
  have hx : p.e ((Kernel.actions s).left (P.g o) x) = o • p.e x :=
    (p.left (P.g o) x.val x.property).trans (ResidueDual.Parameter.left_parameter P o (p.e x))
  change beta W (p.e.symm (o • p.e x)) = P.g o • beta W (p.e.symm (p.e x))
  calc
    _ = beta W ((Kernel.actions s).left (P.g o) x) := by
      rw [← hx, LinearEquiv.symm_apply_apply]
    _ = P.g o • beta W x := beta_left W h s (P.g o) x
    _ = _ := by rw [LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 900000 in
/-- A three-stage record with this very transfer, this comparison, and its period. -/
def threeFromOriginalCoefficient53
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
    (P : ResidueDual.Parameter k W.words.fragment.H0 D)
    (s : (balanced W).Choice) (p : Coefficients (balanced W) s P.actions)
    (T : Type u) [CommRing T] [Algebra k T] [Algebra T Λ] [IsScalarTower k T Λ]
    [IsLocalRing T] [Nontrivial Λ] [Module.Finite T Λ]
    (a : Inputs W T) (roots : Block.RootCondition k)
    (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))) :
    ThreeData (presentation W) := by
  haveI : Module.Finite T W.words.fragment.H0 := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ T W.words.fragment.boundaries).toLinearMap
    (Ideal.Quotient.mkₐ_surjective T W.words.fragment.boundaries)
  exact a.transfer.build T res W.words.fragment.q W.words.fragment.q_surjective roots
    a.bcl a.dimension (NCCR.right_cy T k Λ a.E a.hull res a.iw)
    (compare W a.booth) a.period (finiteMinusOfOriginalCoefficient53 W P s p a.transfer.pres)

theorem threeFromOriginalCoefficient_model53
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
    (P : ResidueDual.Parameter k W.words.fragment.H0 D)
    (s : (balanced W).Choice) (p : Coefficients (balanced W) s P.actions)
    (T : Type u) [CommRing T] [Algebra k T] [Algebra T Λ] [IsScalarTower k T Λ]
    [IsLocalRing T] [Nontrivial Λ] [Module.Finite T Λ]
    (a : Inputs W T) (roots : Block.RootCondition k)
    (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))) :
    (threeFromOriginalCoefficient53 W P s p T a roots res).M = a.transfer.M := rfl

#print axioms finiteMinusOfOriginalCoefficient53
#print axioms threeFromOriginalCoefficient53
#print axioms threeFromOriginalCoefficient_model53
end HigherReconstruction.PeifferBar.Adjoined.NoRollStagePC
end
