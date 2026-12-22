import HigherReconstruction.DiagonalBRTVCWOmegaOriginalConnectorRoof31

/-! The specific degree-minus-one map of Lemma 8.1 on the literal
ordinary cone. These are its two actual normalized Yoneda rows:
δin(h)=pr, and on one normalized letter δex(h)=-θ(m,0).
No ambient big Yoneda category is replaced by a fictitious finite one. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CW81Connector31
open scoped TensorProduct
open BoundedCoh
open OmegaKernel (Ambient reduction mu)
open OmegaScalar (actualActionLinear)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

local instance connectorSignedZeroR31 (M : Coh R) : Module R (stage k M 0) :=
  inferInstanceAs (Module R M.M)

local instance connectorSignedZeroTower31 (M : Coh R) : IsScalarTower k R (stage k M 0) where
  smul_assoc c r x := by
    change (c • r) • (show M.M from x) = (algebraMap k R c) • (r • (show M.M from x))
    rw [Algebra.smul_def,mul_smul]

/-- Only the literal arity-zero map, of degree -1. Its domain in
degree i+1 is the very product read from Cone(i_X). -/
def originalCW81Primitive31 (A : BoundedCoh R) (i : ℤ) :
    (Ambient k R (stage k (A.term (i+1)) 0) × stage k (A.term (i+1+1)) 1) →ₗ[k]
      stage k (A.term (i+1)) 1 :=
  (reduction k R (stage k (A.term (i+1)) 0)).comp (LinearMap.fst k _ _)

theorem originalCW81Primitive_internal31 (A : BoundedCoh R) (i : ℤ)
    (x : (originalConnectorCone31 k A).X (i+1)) :
    (originalConnectorOmega31 k A).d i (originalCW81Primitive31 k A i x) +
      originalCW81Primitive31 k A (i+1) ((originalConnectorCone31 k A).d (i+1) x) =
      (originalConnectorRoofPr31 k A).app (i+1) x := by
  have h := congrArg (fun z : (originalConnectorCone31 k A).X (i+1) => z.2)
    (originalConnectorConeHomotopy_d31 k A i x)
  change (originalConnectorOmega31 k A).d i (originalCW81Primitive31 k A i x) +
    originalCW81Primitive31 k A (i+1) ((originalConnectorCone31 k A).d (i+1) x) =
      (originalConnectorRoofPr31 k A).app (i+1) x - 0 at h
  exact h.trans (sub_zero _)

theorem originalCW81Primitive_exterior31 (A : BoundedCoh R) (i : ℤ) (r : R)
    (x : (originalConnectorCone31 k A).X (i+1)) :
    actualActionLinear k R (A.term (i+1)) r (originalCW81Primitive31 k A i x) -
        originalCW81Primitive31 k A i (r • x) =
      -(GenericRaw.insert k (A.term (i+1)) 0 r ((originalConnectorRoofMu31 k A).app (i+1) x)) := by
  change actualActionLinear k R (A.term (i+1)) r (reduction k R (stage k (A.term (i+1)) 0) x.1) -
    reduction k R (stage k (A.term (i+1)) 0) (originalConnectorLeft31 k R (A.term (i+1)) r x.1) =
      -(GenericRaw.insert k (A.term (i+1)) 0 r (mu k R (stage k (A.term (i+1)) 0) x.1))
  exact LinearMap.congr_fun (originalConnector_deltaExterior31 k R (A.term (i+1)) r) x.1

#print axioms originalCW81Primitive_internal31
#print axioms originalCW81Primitive_exterior31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CW81Connector31
end
