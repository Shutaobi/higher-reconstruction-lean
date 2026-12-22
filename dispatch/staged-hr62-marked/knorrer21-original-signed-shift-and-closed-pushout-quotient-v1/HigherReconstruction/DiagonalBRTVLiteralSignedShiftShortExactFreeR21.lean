import HigherReconstruction.DiagonalBRTVLiteralShiftCohExact31
import HigherReconstruction.DiagonalBRTVLiteralSuspendCokerR31
import HigherReconstruction.DiagonalBRTVLiteralShiftMiddleProjective21
import HigherReconstruction.DiagonalBRTVAffine
import Mathlib.Algebra.Exact

/-! The original R-linear inclusion j_Q has the actual signed
suspension Coker as its quotient. Use exactly the old middle module
and the signed Coker comparison to express its short exact row.
This is the projective-middle datum for the Frobenius construction,
not a statement of stable triangle or of absolute module injectivity. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalSignedShiftQuotientR21 :
    (s.literalShiftFreeCoh31 Q).M →ₗ[R]
      (s.entryCok (Factor.literalSuspendFactor31 Q)).M :=
  (s.literalSuspendCokerR31 Q).symm.toLinearMap.comp (literalShiftProjR31 s Q)

theorem literalSignedShiftQuotientR_surjective21 :
    Function.Surjective (literalSignedShiftQuotientR21 s Q) :=
  (s.literalSuspendCokerR31 Q).symm.surjective.comp (literalShiftProjR_surjective31 s Q)

theorem literalSignedShiftQuotientR_eqZero21 (z : (s.literalShiftFreeCoh31 Q).M) :
    literalSignedShiftQuotientR21 s Q z = 0 ↔ ∃ x, literalShiftInclR31 s Q x = z := by
  let e := s.literalSuspendCokerR31 Q
  have h : e.symm (literalShiftProjR31 s Q z) = 0 ↔ literalShiftProjR31 s Q z = 0 := by
    constructor
    · intro h₀
      exact e.symm.injective (h₀.trans (map_zero e.symm).symm)
    · intro h₀
      exact (congrArg (fun y => e.symm y) h₀).trans (map_zero e.symm)
  exact h.trans (literalShiftCoh_exact31 s Q z)

theorem literalSignedShiftInclR_injective_of_affine21 [Fintype I] (a : Affine F) :
    Function.Injective (literalShiftInclR31 s Q) := by
  apply literalShiftInclR_injective31 s Q
  intro x y h
  apply Subtype.ext
  funext i
  apply a.nonzerodivisor
  have hxy : F • x = F • y :=
    (Q.even x).symm.trans ((congrArg (fun z => Q.d₁ z) h).trans (Q.even y))
  exact congrArg (fun z : Q.size.part (P k I) 0 => z.val i) hxy

theorem literalSignedShift_shortExactFreeR21 [Fintype I] [IsLocalRing R] (a : Affine F) :
    Module.Free R (s.literalShiftFreeCoh31 Q).M ∧
    Function.Injective (literalShiftInclR31 s Q) ∧
    Function.Surjective (literalSignedShiftQuotientR21 s Q) ∧
    Function.Exact (literalShiftInclR31 s Q) (literalSignedShiftQuotientR21 s Q) :=
  ⟨literalShiftFreeCoh_freeFromOddRetract21 s Q,literalSignedShiftInclR_injective_of_affine21 s Q a,
    literalSignedShiftQuotientR_surjective21 s Q,literalSignedShiftQuotientR_eqZero21 s Q⟩

#print axioms literalSignedShiftQuotientR21
#print axioms literalSignedShiftQuotientR_surjective21
#print axioms literalSignedShiftQuotientR_eqZero21
#print axioms literalSignedShiftInclR_injective_of_affine21
#print axioms literalSignedShift_shortExactFreeR21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
