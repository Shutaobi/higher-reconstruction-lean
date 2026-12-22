import HigherReconstruction.HR67GZOriginalReverseGradientLength
import HigherReconstruction.HR67GZOriginalLengthCoordinateReindex
import HigherReconstruction.HR67OriginalMarkedNativePairedReverseEquation

/-! Actual reverse d(a*) on the fixed marked input, read and reassembled
in the full original path product. Its old End value vanishes only after
the whole family is reassembled as the same boundary. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg Moser
open scoped Classical

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
namespace OriginalSingleCurveHZeroInput
variable {D : EndAugmented (k:=k) a}
    (P : OriginalSingleCurveHZeroInput a res D)

theorem originalReverse_PC_length_read (j : P.J) (n : ℕ)
    (p : {p : (PCDual.GZ.gamma P.q).Path // p.arrows.length = n}) :
    originalLengthCoordinates (PCDual.GZ.gamma P.q)
      ((P.E.differential.pathChart (none : Option Unit)).values
        (((P.E.differential.pc (none : Option Unit)).space.data.pc.d) (originalPCReverse P.E j))) n p =
      originalReverseGradientAtLength P.q P.W j n p := by
  change (P.E.differential.pathChart (none : Option Unit)).values
    (((P.E.differential.pc (none : Option Unit)).space.data.pc.d) (originalPCReverse P.E j)) p.val = _
  calc
    _ = originalNegativeReverseCoeff P.q (-P.W) j p.val := originalReverse_eq10_9 a res P j p.val
    _ = -gradient P.q (-P.W) j p.val := originalNegativeReverseCoeff_eq P.q (-P.W) j p.val
    _ = gradient P.q P.W j p.val := by rw [gradient_neg, neg_neg]
    _ = _ := (originalReverseGradientAtLength_eq P.q P.W j n p).symm

theorem originalReverse_PC_length_reassembly (j : P.J) :
    (originalLengthCoordinates (PCDual.GZ.gamma P.q)).symm
      (originalReverseGradientAtLength P.q P.W j) =
    (P.E.differential.pathChart (none : Option Unit)).values
      (((P.E.differential.pc (none : Option Unit)).space.data.pc.d) (originalPCReverse P.E j)) := by
  apply (originalLengthCoordinates (PCDual.GZ.gamma P.q)).injective
  rw [LinearEquiv.apply_symm_apply]
  funext n p
  exact (originalReverse_PC_length_read a res P j n p).symm

theorem originalReverse_PC_length_reassembly_oldEnd_zero (j : P.J) :
    P.α ((boundariesZero P.E).mkQ (degreeProjection 0
      ((originalLengthCoordinates (PCDual.GZ.gamma P.q)).symm (originalReverseGradientAtLength P.q P.W j)))) =
      0 := by
  have h : (originalLengthCoordinates (PCDual.GZ.gamma P.q)).symm
        (originalReverseGradientAtLength P.q P.W j) =
      originalNegativeReverseCoeff P.q (-P.W) j :=
    (originalReverse_PC_length_reassembly a res P j).trans (funext (originalReverse_eq10_9 a res P j))
  rw [h]
  exact originalReverse_eq10_9_oldEnd_zero a res P j

#print axioms originalReverse_PC_length_read
#print axioms originalReverse_PC_length_reassembly
#print axioms originalReverse_PC_length_reassembly_oldEnd_zero
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
