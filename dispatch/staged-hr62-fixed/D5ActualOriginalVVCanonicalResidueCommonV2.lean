import D5GeoKMOriginalResidualCanonicalPivotTransition
import D5ActualFirstVPivotOriginalResidue
import Mathlib.Tactic.Ring

/-! On *whole* actual ordered V/V overlaps there is a common
normalized X′ and v. The X′ multiplier is injective there:
the actual switched pivot embeds into the same old dense
chart and the image of X′ is a unit. This is the cancellation
needed to descend the common residue, before asserting any
line-bundle or proper-duality theorem. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
open W4Universal UniversalResidual UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalSwitchedResidueX (r : Fin 5) (J : Finset (Fin 4)) : SwitchedPivot K r J :=
  universalSwitchedOldBase K r J (oldVX K)

def originalSwitchedResidueV (r : Fin 5) (J : Finset (Fin 4)) : SwitchedPivot K r J :=
  universalSwitchedOldBase K r J (oldVCoeff K (MvPolynomial.X none))

omit [CharZero K] in
theorem originalSwitchedResidueX_reads_pivot (r : Fin 5) (J : Finset (Fin 4)) :
    openSwitchedPivot K r J (firstVOriginalNormalizedPivotRead K r (firstVActualXPrimePoly K)) =
      originalSwitchedResidueX K r J := by
  change _ = openSwitchedPivot K r J (oldToResidual K r (oldVX K))
  rw [firstVOriginalNormalizedPivotRead_xPrime, oldToResidual_X]

omit [CharZero K] in
theorem originalSwitchedResidueV_reads_pivot (r : Fin 5) (J : Finset (Fin 4)) :
    openSwitchedPivot K r J
        (firstVOriginalNormalizedPivotRead K r (Polynomial.C (oldUV K))) =
      originalSwitchedResidueV K r J := by
  change _ = openSwitchedPivot K r J (oldToResidual K r (oldVCoeff K (MvPolynomial.X none)))
  rw [firstVOriginalNormalizedPivotRead_v, oldToResidual_C]

theorem originalSwitchedResidueX_transition (r s : Fin 5) (hrs : r ≤ s) :
    originalSwitchedPivotTransition K r s hrs (originalSwitchedResidueX K r (changingSlots r s)) =
      originalSwitchedResidueX K s (changingSlots r s) :=
  originalSwitchedPivotTransition_old K r s hrs (oldVX K)

theorem originalSwitchedResidueV_transition (r s : Fin 5) (hrs : r ≤ s) :
    originalSwitchedPivotTransition K r s hrs (originalSwitchedResidueV K r (changingSlots r s)) =
      originalSwitchedResidueV K s (changingSlots r s) :=
  originalSwitchedPivotTransition_old K r s hrs (oldVCoeff K (MvPolynomial.X none))

theorem originalSwitchedResidueX_dense_read (r : Fin 5) (J : Finset (Fin 4)) :
    localizedResidualSigma K r J (originalSwitchedResidueX K r J) = gX K := by
  change localizedResidualSigma K r J (openSwitchedPivot K r J (oldToResidual K r (oldVX K))) = _
  rw [localizedResidualSigma_read, oldToResidual_X, residualDenseSigma_oldX]

private def originalResidueDenseXInv : OldVDense K :=
  gY K * gCoeff K (MvPolynomial.C (-((2 : K)⁻¹))) * gInvProd K

theorem originalResidueDenseX_mul_inv : gX K * originalResidueDenseXInv K = 1 := by
  have h : gInvY K = gCoeff K (MvPolynomial.C (-((2 : K)⁻¹))) * gX K * gInvProd K := rfl
  calc
    gX K * originalResidueDenseXInv K = gY K * gInvY K := by
      rw [originalResidueDenseXInv, h]
      ring
    _ = 1 := universal_w4_old_dense_y_unit K

theorem originalSwitchedResidueX_mul_inj (r : Fin 5) (J : Finset (Fin 4)) :
    Function.Injective (fun a : SwitchedPivot K r J => originalSwitchedResidueX K r J * a) := by
  intro a b e
  apply localizedResidualSigma_injective K r J
  let g := localizedResidualSigma K r J
  have ee : g (originalSwitchedResidueX K r J * a) =
      g (originalSwitchedResidueX K r J * b) := congrArg g e
  change localizedResidualSigma K r J (originalSwitchedResidueX K r J * a) =
      localizedResidualSigma K r J (originalSwitchedResidueX K r J * b) at ee
  rw [map_mul, map_mul, originalSwitchedResidueX_dense_read] at ee
  change gX K * g a = gX K * g b at ee
  have hu : originalResidueDenseXInv K * gX K = 1 :=
    (mul_comm _ _).trans (originalResidueDenseX_mul_inv K)
  change g a = g b
  calc
    _ = originalResidueDenseXInv K * (gX K * g a) := by rw [← mul_assoc, hu, one_mul]
    _ = originalResidueDenseXInv K * (gX K * g b) := congrArg _ ee
    _ = _ := by rw [← mul_assoc, hu, one_mul]

#print axioms originalSwitchedResidueX_reads_pivot
#print axioms originalSwitchedResidueV_reads_pivot
#print axioms originalSwitchedResidueX_transition
#print axioms originalSwitchedResidueV_transition
#print axioms originalSwitchedResidueX_dense_read
#print axioms originalResidueDenseX_mul_inv
#print axioms originalSwitchedResidueX_mul_inj
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
end
