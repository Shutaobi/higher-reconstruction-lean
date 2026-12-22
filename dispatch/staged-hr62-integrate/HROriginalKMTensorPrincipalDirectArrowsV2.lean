import HROriginalKMTensorUniversalTools
import Mathlib.RingTheory.Localization.BaseChange

/-! Abstract localization targets with fixed ring/algebra dictionaries.
The tensor is taken with the given ring F of the actual open, never with
a newly synthesized algebra instance on Localization.Away d. -/

open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorPrincipalDirect

open HROriginalKMTensorUniversalTools
universe u

variable (R S E F L U : Type u)
variable [CommRing R] [CommRing S] [CommRing E] [CommRing F] [CommRing L] [CommRing U]
variable [Algebra R S] [Algebra R E] [Algebra R F] [Algebra E L] [Algebra (S ⊗[R] E) U]

structure Data where
  d : E
  b : E →+* F
  bOver : b.comp (algebraMap R E) = algebraMap R F
  origLoc : IsLocalization.Away d L
  newLoc : IsLocalization.Away (tensorRightRing R S E d) U
  e : L ≃+* F
  reads : e.toRingHom.comp (algebraMap E L) = b

variable {R S E F L U}
variable (P : Data R S E F L U)

def baseChangeRingMap (b : E →+* F) (hb : b.comp (algebraMap R E) = algebraMap R F) :
    S ⊗[R] E →+* S ⊗[R] F :=
  (Algebra.TensorProduct.map (AlgHom.id R S)
    (⟨b, fun a => DFunLike.congr_fun hb a⟩ : E →ₐ[R] F)).toRingHom

theorem baseChangeRingMap_left (b : E →+* F) (hb : b.comp (algebraMap R E) = algebraMap R F) (x : S) :
    baseChangeRingMap (R := R) (S := S) b hb (tensorLeftRing R S E x) = tensorLeftRing R S F x := by
  change Algebra.TensorProduct.map (AlgHom.id R S)
    (⟨b, fun a => DFunLike.congr_fun hb a⟩ : E →ₐ[R] F)
      (x ⊗ₜ[R] (1 : E)) = x ⊗ₜ[R] (1 : F)
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

theorem baseChangeRingMap_right (b : E →+* F) (hb : b.comp (algebraMap R E) = algebraMap R F) (x : E) :
    baseChangeRingMap (R := R) (S := S) b hb (tensorRightRing R S E x) = tensorRightRing R S F (b x) := by
  change Algebra.TensorProduct.map (AlgHom.id R S)
    (⟨b, fun a => DFunLike.congr_fun hb a⟩ : E →ₐ[R] F)
      ((1 : S) ⊗ₜ[R] x) = (1 : S) ⊗ₜ[R] b x
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rfl

def Data.onWhole : S ⊗[R] E →+* S ⊗[R] F := baseChangeRingMap (R := R) (S := S) P.b P.bOver

private theorem Data.onWhole_at_d_isUnit :
    IsUnit (P.onWhole (tensorRightRing R S E P.d)) := by
  letI := P.origLoc
  have h : P.e (algebraMap E L P.d) = P.b P.d := DFunLike.congr_fun P.reads P.d
  rw [Data.onWhole, baseChangeRingMap_right, ← h]
  exact IsUnit.map (tensorRightRing R S F)
    (IsUnit.map P.e.toRingHom (IsLocalization.Away.algebraMap_isUnit (S := L) P.d))

def Data.fromNewLocalization : U →+* S ⊗[R] F := by
  letI := P.newLoc
  exact IsLocalization.Away.lift (S := U) (g := P.onWhole)
    (tensorRightRing R S E P.d) P.onWhole_at_d_isUnit

theorem Data.fromNewLocalization_reads (x : S ⊗[R] E) :
    P.fromNewLocalization (algebraMap (S ⊗[R] E) U x) = P.onWhole x := by
  letI := P.newLoc
  exact IsLocalization.Away.lift_eq (S := U) (g := P.onWhole)
    (tensorRightRing R S E P.d) P.onWhole_at_d_isUnit x

private theorem Data.chart_to_new_at_d_isUnit :
    IsUnit (((algebraMap (S ⊗[R] E) U).comp (tensorRightRing R S E)) P.d) := by
  letI := P.newLoc
  exact IsLocalization.Away.algebraMap_isUnit (S := U) (tensorRightRing R S E P.d)

def Data.oldLocToNew : L →+* U := by
  letI := P.origLoc
  exact IsLocalization.Away.lift (S := L)
    (g := (algebraMap (S ⊗[R] E) U).comp (tensorRightRing R S E))
    P.d P.chart_to_new_at_d_isUnit

theorem Data.oldLocToNew_reads (x : E) :
    P.oldLocToNew (algebraMap E L x) = algebraMap (S ⊗[R] E) U (tensorRightRing R S E x) := by
  letI := P.origLoc
  exact IsLocalization.Away.lift_eq (S := L)
    (g := (algebraMap (S ⊗[R] E) U).comp (tensorRightRing R S E))
    P.d P.chart_to_new_at_d_isUnit x

#print axioms baseChangeRingMap_left
#print axioms baseChangeRingMap_right
#print axioms Data.fromNewLocalization_reads
#print axioms Data.oldLocToNew_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorPrincipalDirect
