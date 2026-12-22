import HigherReconstruction.DiagonalBRTVCWOmegaOriginalConnectorRoof31

/-! The §8.1 roof deformation retraction is genuinely k-linear.
Its linear section and homotopy read the very functions whose
cochain identities are verified in OriginalConnectorRoof31. This
does not claim that either homotopy is R-linear. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CW81Connector31
open BoundedCoh
open OmegaKernel (Ambient unitLift reduction)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

local instance connectorRelativeZeroR31 (M : Coh R) : Module R (stage k M 0) :=
  inferInstanceAs (Module R M.M)

local instance connectorRelativeZeroTower31 (M : Coh R) : IsScalarTower k R (stage k M 0) where
  smul_assoc c r x := by
    change (c • r) • (show M.M from x) = (algebraMap k R c) • (r • (show M.M from x))
    rw [Algebra.smul_def,mul_smul]

abbrev originalConnectorConeTerm31 (A : BoundedCoh R) (i : ℤ) :=
  Ambient k R (stage k (A.term i) 0) × stage k (A.term (i+1)) 1

def originalConnectorSectionLinear31 (A : BoundedCoh R) (i : ℤ) :
    stage k (A.term i) 0 →ₗ[k] originalConnectorConeTerm31 k A i :=
  (unitLift k R (stage k (A.term i) 0)).prod 0

def originalConnectorHomotopyLinear31 (A : BoundedCoh R) (i : ℤ) :
    originalConnectorConeTerm31 k A (i+1) →ₗ[k] originalConnectorConeTerm31 k A i :=
  (0 : originalConnectorConeTerm31 k A (i+1) →ₗ[k] Ambient k R (stage k (A.term i) 0)).prod
    ((reduction k R (stage k (A.term (i+1)) 0)).comp (LinearMap.fst k _ _))

theorem originalConnectorSectionLinear_apply31 (A : BoundedCoh R) (i : ℤ) (x : stage k (A.term i) 0) :
    originalConnectorSectionLinear31 k A i x = originalConnectorSection31 k A i x := rfl

theorem originalConnectorHomotopyLinear_apply31 (A : BoundedCoh R) (i : ℤ)
    (x : originalConnectorConeTerm31 k A (i+1)) :
    originalConnectorHomotopyLinear31 k A i x = originalConnectorConeHomotopy31 k A i x := rfl

#print axioms originalConnectorSectionLinear_apply31
#print axioms originalConnectorHomotopyLinear_apply31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CW81Connector31
end
