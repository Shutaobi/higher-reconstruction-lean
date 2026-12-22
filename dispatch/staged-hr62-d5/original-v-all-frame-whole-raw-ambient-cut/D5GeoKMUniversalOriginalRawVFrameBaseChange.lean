import D5GeoKMUniversalOriginalRawVFrameCut
import Mathlib.RingTheory.TensorProduct.Basic

/-! The actual raw and normalized v-frame cuts are equivalent over
the original *first-v product* algebra, not just as abstract rings.
Any actual base change along that prescribed base uses the same
quotient and its scalar map. No closure kernel is recomputed. -/
noncomputable section
open scoped TensorProduct
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u v
variable (K : Type u) [Field K] [CharZero K]

def firstVRawResidualScalar (frame : Fin 4 → Bool) : FirstUProduct K →+* FirstVRawResidualFrameCut K frame :=
  (Ideal.Quotient.mk (RingHom.ker (firstVRawResidualBPvRead K frame))).comp MvPolynomial.C

def firstVNormalizedResidualScalar (frame : Fin 4 → Bool) :
    FirstUProduct K →+* ActualOriginalVFrameCut K frame :=
  (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame))).comp
    (MvPolynomial.C.comp (firstVRawToOldV K))

theorem firstVRawResidualClosure_original_scalar (frame : Fin 4 → Bool) :
    (firstVRawResidualFrameClosureEquiv K frame).toRingHom.comp (firstVRawResidualScalar K frame) =
      firstVNormalizedResidualScalar K frame := by
  apply RingHom.ext
  intro x
  exact firstVRawResidualFrameClosure_C K frame x

local instance firstVRawResidualFirstProductAlgebra (frame : Fin 4 → Bool) :
    Algebra (FirstUProduct K) (FirstVRawResidualFrameCut K frame) :=
  (firstVRawResidualScalar K frame).toAlgebra

local instance firstVNormalizedResidualFirstProductAlgebra (frame : Fin 4 → Bool) :
    Algebra (FirstUProduct K) (ActualOriginalVFrameCut K frame) :=
  (firstVNormalizedResidualScalar K frame).toAlgebra

def firstVRawResidualFrameClosureAlgEquiv (frame : Fin 4 → Bool) :
    FirstVRawResidualFrameCut K frame ≃ₐ[FirstUProduct K] ActualOriginalVFrameCut K frame where
  toRingEquiv := firstVRawResidualFrameClosureEquiv K frame
  commutes' x := DFunLike.congr_fun (firstVRawResidualClosure_original_scalar K frame) x

variable (T : Type v) [CommRing T] [Algebra (FirstUProduct K) T]

def firstVResidualActualBaseChange (frame : Fin 4 → Bool) :
    T ⊗[FirstUProduct K] FirstVRawResidualFrameCut K frame ≃ₐ[FirstUProduct K]
      T ⊗[FirstUProduct K] ActualOriginalVFrameCut K frame :=
  Algebra.TensorProduct.congr (AlgEquiv.refl (FirstUProduct K) T) (firstVRawResidualFrameClosureAlgEquiv K frame)

theorem firstVResidualActualBaseChange_tmul (frame : Fin 4 → Bool)
    (t : T) (x : FirstVRawResidualFrameCut K frame) :
    firstVResidualActualBaseChange K T frame (t ⊗ₜ[FirstUProduct K] x) =
      t ⊗ₜ[FirstUProduct K] firstVRawResidualFrameClosureEquiv K frame x := rfl

theorem firstVResidualActualBaseChange_original_scalar (frame : Fin 4 → Bool) (t : T) (a : FirstUProduct K) :
    firstVResidualActualBaseChange K T frame
        (t ⊗ₜ[FirstUProduct K]
          Ideal.Quotient.mk (RingHom.ker (firstVRawResidualBPvRead K frame)) (MvPolynomial.C a)) =
      t ⊗ₜ[FirstUProduct K]
        Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame)) (MvPolynomial.C (firstVRawToOldV K a)) := by
  rw [firstVResidualActualBaseChange_tmul, firstVRawResidualFrameClosure_C]

#print axioms firstVRawResidualClosure_original_scalar
#print axioms firstVRawResidualFrameClosureAlgEquiv
#print axioms firstVResidualActualBaseChange_tmul
#print axioms firstVResidualActualBaseChange_original_scalar

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
