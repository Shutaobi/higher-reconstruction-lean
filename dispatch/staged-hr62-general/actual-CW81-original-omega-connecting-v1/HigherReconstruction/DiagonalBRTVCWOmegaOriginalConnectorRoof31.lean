import HigherReconstruction.DiagonalBRTVCWOmegaOriginalConnectorComplex31
import HigherReconstruction.DiagonalBRTVCWOmegaOriginalConnectorExterior31
import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31

/-! The actual ordinary roof of Prop. 8.2: (m,0) : Cone(i) → X
and pr : Cone(i) → Ωnc(X). Their labels are allowed large.
A coefficient-linear section and the literal reduction homotopy
give the relative quasi-isomorphism, with no new projectivity of X. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CW81Connector31
open scoped TensorProduct
open BoundedCoh
open DiagonalTower (Cochain Chain Quasi)
open BoundedSourceTensor (sourceD sourceD_prepend)
open OmegaKernel (reduction reduction_tmul back unitLift mu)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

local instance connectorRoofZeroR31 (M : Coh R) : Module R (stage k M 0) :=
  inferInstanceAs (Module R M.M)

local instance connectorRoofZeroTower31 (M : Coh R) : IsScalarTower k R (stage k M 0) where
  smul_assoc c r x := by
    change (c • r) • (show M.M from x) = (algebraMap k R c) • (r • (show M.M from x))
    rw [Algebra.smul_def,mul_smul]

abbrev originalConnectorCone31 (A : BoundedCoh R) :=
  DiagonalTriangle.mappingCone (originalConnectorInclusion31 k A)

def originalConnectorOmega31 (A : BoundedCoh R) : Cochain.{u,u} R where
  X i := (originalConnectorN31 k A).X (i+1)
  d i := -(originalConnectorN31 k A).d (i+1)
  dd i x := by
    change -(originalConnectorN31 k A).d (i+1+1) (-(originalConnectorN31 k A).d (i+1) x) = 0
    rw [map_neg,(originalConnectorN31 k A).dd,neg_zero,neg_zero]

def originalConnectorRoofPr31 (A : BoundedCoh R) :
    Chain (originalConnectorCone31 k A) (originalConnectorOmega31 k A) where
  app _ := LinearMap.snd R _ _
  comm _ _ := rfl

def originalConnectorRoofMu31 (A : BoundedCoh R) :
    Chain (originalConnectorCone31 k A) A.cochain where
  app i := ((originalConnectorMu31 k A).app i).comp (LinearMap.fst R _ _)
  comm i x := by
    rcases x with ⟨y,z⟩
    change A.cochain.d i ((originalConnectorMu31 k A).app i y) =
      (originalConnectorMu31 k A).app (i+1)
        ((originalConnectorAmbient31 k A).d i y + (originalConnectorInclusion31 k A).app (i+1) z)
    rw [map_add,originalConnector_mu_back_zero31,add_zero]
    exact (originalConnectorMu31 k A).comm i y

def originalConnectorSection31 (A : BoundedCoh R) (i : ℤ) :
    A.cochain.X i → (originalConnectorCone31 k A).X i :=
  fun x => (unitLift k R (stage k (A.term i) 0) x,0)

def originalConnectorConeHomotopy31 (A : BoundedCoh R) (i : ℤ) :
    (originalConnectorCone31 k A).X (i+1) → (originalConnectorCone31 k A).X i :=
  fun x => (0,reduction k R (stage k (A.term (i+1)) 0) x.1)

theorem originalConnectorSection_zero31 (A : BoundedCoh R) (i : ℤ) :
    originalConnectorSection31 k A i 0 = 0 := by
  apply Prod.ext
  · exact map_zero (unitLift k R (stage k (A.term i) 0))
  · rfl

theorem originalConnectorConeHomotopy_zero31 (A : BoundedCoh R) (i : ℤ) :
    originalConnectorConeHomotopy31 k A i 0 = 0 := by
  apply Prod.ext
  · rfl
  · exact map_zero (reduction k R (stage k (A.term (i+1)) 0))

theorem originalConnectorSection_d31 (A : BoundedCoh R) (i : ℤ) (x : A.cochain.X i) :
    (originalConnectorCone31 k A).d i (originalConnectorSection31 k A i x) =
      originalConnectorSection31 k A (i+1) (A.cochain.d i x) := by
  apply Prod.ext
  · change originalConnectorAmbientD31 k A i (1 ⊗ₜ[k] x) +
      (originalConnectorInclusion31 k A).app (i+1) 0 = 1 ⊗ₜ[k] A.cochain.d i x
    rw [map_zero,add_zero,originalConnectorAmbientD_tmul31]
    rfl
  · change -(originalConnectorN31 k A).d (i+1) 0 = 0
    rw [map_zero,neg_zero]

theorem originalConnectorRoofMu_section31 (A : BoundedCoh R) (i : ℤ) (x : A.cochain.X i) :
    (originalConnectorRoofMu31 k A).app i (originalConnectorSection31 k A i x) = x := by
  change (1 : R) • x = x
  exact one_smul R x

private theorem originalConnectorReduction_d31 (A : BoundedCoh R) (i : ℤ)
    (x : (originalConnectorAmbient31 k A).X i) :
    reduction k R (stage k (A.term (i+1)) 0) ((originalConnectorAmbient31 k A).d i x) =
      (originalConnectorN31 k A).d i (reduction k R (stage k (A.term i) 0) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x => rfl
  | add x y hx hy => simp only [map_add,hx,hy]

theorem originalConnectorConeHomotopy_d31 (A : BoundedCoh R) (i : ℤ)
    (x : (originalConnectorCone31 k A).X (i+1)) :
    (originalConnectorCone31 k A).d i (originalConnectorConeHomotopy31 k A i x) +
      originalConnectorConeHomotopy31 k A (i+1) ((originalConnectorCone31 k A).d (i+1) x) =
    x - originalConnectorSection31 k A (i+1) ((originalConnectorRoofMu31 k A).app (i+1) x) := by
  rcases x with ⟨y,z⟩
  apply Prod.ext
  · change ((originalConnectorAmbient31 k A).d i 0 +
        back k R (stage k (A.term (i+1)) 0) (reduction k R (stage k (A.term (i+1)) 0) y)) + 0 =
      y - unitLift k R (stage k (A.term (i+1)) 0) (mu k R (stage k (A.term (i+1)) 0) y)
    rw [map_zero,zero_add,add_zero]
    exact (eq_sub_iff_add_eq).2 (originalConnector_back_reduction_add_unit31 k R (A.term (i+1)) y)
  · change -(originalConnectorN31 k A).d (i+1) (reduction k R (stage k (A.term (i+1)) 0) y) +
        reduction k R (stage k (A.term (i+1+1)) 0)
          ((originalConnectorAmbient31 k A).d (i+1) y + back k R (stage k (A.term (i+1+1)) 0) z) =
      z - 0
    rw [map_add,← originalConnectorReduction_d31,originalConnector_reduction_back31,sub_zero]
    abel

theorem originalConnectorRoofMu_quasi31 (A : BoundedCoh R) :
    Quasi (originalConnectorRoofMu31 k A) := by
  constructor
  · intro i x hx
    refine ⟨originalConnectorSection31 k A (i+1) x,?_,0,?_⟩
    · rw [originalConnectorSection_d31,hx,originalConnectorSection_zero31]
    · rw [originalConnectorRoofMu_section31,map_zero,add_zero]
  · rintro i x hx ⟨y,hy⟩
    have h := originalConnectorConeHomotopy_d31 k A i x
    rw [hx,originalConnectorConeHomotopy_zero31,add_zero] at h
    refine ⟨originalConnectorConeHomotopy31 k A i x + originalConnectorSection31 k A i y,?_⟩
    rw [map_add,h,originalConnectorSection_d31,hy,sub_add_cancel]

#print axioms originalConnectorRoofPr31
#print axioms originalConnectorConeHomotopy_d31
#print axioms originalConnectorRoofMu_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CW81Connector31
end
