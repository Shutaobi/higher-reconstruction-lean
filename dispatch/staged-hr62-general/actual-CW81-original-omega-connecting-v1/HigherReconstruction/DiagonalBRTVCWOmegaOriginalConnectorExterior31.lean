import HigherReconstruction.DiagonalBRTVSYStalkOmegaScalar
import HigherReconstruction.DiagonalBRTVSYStalkGenericRaw

/-! The original negative exterior term in Lemma 8.1, on the *same*
normalized Ω-one stage and true unnormalized tensor. This reads the
degree-minus-one reduction's defect relative to a left multiplication.
No finite-generation assumption is made on R⊗_k M or Ω(M). -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CW81Connector31
open scoped TensorProduct
open OmegaKernel (Ambient mu mu_tmul reduction reduction_tmul back corrected back_reduction
  encode decode decode_encode unitLift)
open OmegaScalar (actualActionLinear actualActionLinear_pure)
universe u
variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]

local instance connectorStageZeroR31 (M : Coh R) : Module R (stage k M 0) :=
  inferInstanceAs (Module R M.M)

local instance connectorStageZeroTower31 (M : Coh R) : IsScalarTower k R (stage k M 0) where
  smul_assoc c r x := by
    change (c • r) • (show M.M from x) = (algebraMap k R c) • (r • (show M.M from x))
    rw [Algebra.smul_def,mul_smul]

def originalConnectorLeft31 (M : Coh R) (r : R) :
    Ambient k R (stage k M 0) →ₗ[k] Ambient k R (stage k M 0) :=
  (LinearMap.lsmul R (Ambient k R (stage k M 0)) r).restrictScalars k

theorem originalConnector_deltaExterior31 (M : Coh R) (r : R) :
    (actualActionLinear k R M r).comp (reduction k R (stage k M 0)) -
      (reduction k R (stage k M 0)).comp (originalConnectorLeft31 k R M r) =
    -((GenericRaw.insert k M 0 r).comp ((mu k R (stage k M 0)).restrictScalars k)) := by
  refine TensorProduct.ext' (M:=R) (N:=stage k M 0) ?_
  intro a x
  change actualActionLinear k R M r (reduction k R (stage k M 0) (a ⊗ₜ[k] x)) -
    reduction k R (stage k M 0) ((r*a) ⊗ₜ[k] x) = -(letter k r ⊗ₜ[k] (a • x))
  rw [reduction_tmul,reduction_tmul,actualActionLinear_pure]
  abel

theorem originalConnector_reduction_back31 (M : Coh R) (z : stage k M 1) :
    reduction k R (stage k M 0) (back k R (stage k M 0) z) = z :=
  LinearMap.congr_fun (decode_encode k R (stage k M 0)) z

theorem originalConnector_back_reduction_add_unit31 (M : Coh R) (y : Ambient k R (stage k M 0)) :
    back k R (stage k M 0) (reduction k R (stage k M 0) y) +
      unitLift k R (stage k M 0) (mu k R (stage k M 0) y) = y := by
  have h : back k R (stage k M 0) (reduction k R (stage k M 0) y) =
      corrected k R (stage k M 0) y := LinearMap.congr_fun (back_reduction k R (stage k M 0)) y
  rw [h]
  exact sub_add_cancel _ _

#print axioms originalConnector_deltaExterior31
#print axioms originalConnector_reduction_back31
#print axioms originalConnector_back_reduction_add_unit31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CW81Connector31
end
