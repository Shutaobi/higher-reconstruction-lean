import HigherReconstruction.PaperJoins.Sec051ActualExtStageRepresentativeFractions
import HigherReconstruction.PaperJoins.Sec051OriginalMCMCoefficientStatement

/-! Evaluate the actual Proposition 5.1 comparison on an Ext-stage
representative on the true centre. No new projectors or dualities are inputs. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport
attribute [local instance] cechKModule51
universe u

section Marked
variable {k R B Λ D : Type u} [Field k] [CommRing R] [Algebra k R]
    [Ring B] [Algebra R B] [Algebra k B] [Ring Λ] [Algebra k Λ] [Ring D] [Algebra k D]
    {W : HAdjoin.Data k Λ} {P : Pack k W.words.fragment.H0}
    {β : B ≃ₐ[k] W.words.fragment.H0} {t : R}

local instance centreScalars51 (R B : Type u) [CommRing R] [Ring B] [Algebra R B] :
    Algebra (Subalgebra.center R B) B :=
  (Subalgebra.center R B).val.toRingHom.toAlgebra'
    (fun z b => ((Subalgebra.mem_center_iff.mp z.property) b).symm)

private theorem originalParameterMemCentreJac51
    (h : (centrePrincipal51 R B t).radical = centreJac51 R B) :
    algebraMap R (Subalgebra.center R B) t ∈ centreJac51 R B := by
  rw [←h]
  refine ⟨1,?_⟩
  rw [pow_one]
  exact Ideal.subset_span (Set.mem_singleton _)

set_option maxHeartbeats 700000 in
/-- This is literally the existing Prop. 5.1 coefficient, evaluated on every
stage generator identified by the positive Yoneda-to-Čech formula. -/
theorem originalMarkedExtStageFraction51
    (s : OriginalCoefficientAtCech51 W P β t D)
    (v : COS.H (full W) (-1)) (n : ℕ)
    (u : ↥((centreJac51 R B)^n) →ₗ[Subalgebra.center R B] B) :
    s.coefficient (s.geometric.e v)
        (Loc.ExtStage.extStageLayer51 t (centreJac51 R B)
          (originalParameterMemCentreJac51 s.support) n u) =
      Omega.unwrap (s.geometric.e v) (Parameter.slot (k:=k) n
        (P.chart.q (β (u ⟨(algebraMap R (Subalgebra.center R B) t)^n,
          Ideal.pow_mem_pow (originalParameterMemCentreJac51 s.support) n⟩)))) := by
  let x : ↥((centreJac51 R B)^n) := ⟨(algebraMap R (Subalgebra.center R B) t)^n,
    Ideal.pow_mem_pow (originalParameterMemCentreJac51 s.support) n⟩
  change s.coefficient (s.geometric.e v) (Loc.layer t B n (u x)) =
    Omega.unwrap (s.geometric.e v) (Parameter.slot (k:=k) n (P.chart.q (β (u x))))
  simpa only [LinearEquiv.apply_symm_apply] using
    s.fraction ((fullHminus W).symm v) n (u x)

set_option maxHeartbeats 700000 in
/-- Central scalars justify both matrix actions; neither a nor b is required
to be central. The domain and its power ideal stay on the original centre. -/
theorem originalMarkedExtStageSandwich51
    (s : OriginalCoefficientAtCech51 W P β t D) (a b : B) (n : ℕ)
    (u : ↥((centreJac51 R B)^n) →ₗ[Subalgebra.center R B] B) :
    Loc.onH t B ((LinearMap.mulLeft R b).comp (LinearMap.mulRight R a))
        (Loc.ExtStage.extStageLayer51 t (centreJac51 R B)
          (originalParameterMemCentreJac51 s.support) n u) =
      Loc.ExtStage.extStageLayer51 t (centreJac51 R B)
        (originalParameterMemCentreJac51 s.support) n
        (((LinearMap.mulLeft (Subalgebra.center R B) b).comp
          (LinearMap.mulRight (Subalgebra.center R B) a)).comp u) :=
  Loc.onH_layer t B ((LinearMap.mulLeft R b).comp (LinearMap.mulRight R a)) n _

end Marked
#print axioms originalMarkedExtStageFraction51
#print axioms originalMarkedExtStageSandwich51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end