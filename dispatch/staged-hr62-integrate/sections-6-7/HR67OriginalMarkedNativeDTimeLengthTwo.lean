import HigherReconstruction.HR67GZOriginalMomentLengthTwoCoefficients
import HigherReconstruction.HR67GZOriginalLengthCoordinateReindex
import HigherReconstruction.HR67OriginalMarkedNativeTotalMoment

/-! The bounded original coefficients of d(z) for the same marked P.
Here the projection is word length two, not cohomological degree two. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg
open scoped Classical

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
namespace OriginalSingleCurveHZeroInput
variable {D : EndAugmented (k:=k) a}
    (P : OriginalSingleCurveHZeroInput a res D)

theorem originalTotalTime_PC_coeff_twoZeroExtend :
    letI := P.fin
    chart.values (((P.E.differential.pc (none : Option Unit)).space.data.pc.d)
        (originalTotalPCTime P.E)) =
      originalLengthZeroExtend (PCDual.GZ.gamma P.q) 2
        (originalMomentTwoCoefficients (k:=k) P.q Finset.univ) := by
  letI := P.fin
  rw [originalTotalTime_eq10_7 a res P, originalTotalPCMoment_coeff]
  exact (originalUncutMoment_eq_twoZeroExtend (k:=k) P.q Finset.univ).symm

theorem originalTotalTime_PC_coeff_lengthTwo_read
    (p : {p : (PCDual.GZ.gamma P.q).Path // p.arrows.length = 2}) :
    letI := P.fin
    originalLengthCoordinates (PCDual.GZ.gamma P.q)
      (chart.values (((P.E.differential.pc (none : Option Unit)).space.data.pc.d)
        (originalTotalPCTime P.E))) 2 p =
      originalMomentTwoCoefficients (k:=k) P.q Finset.univ p := by
  letI := P.fin
  change chart.values (((P.E.differential.pc (none : Option Unit)).space.data.pc.d)
    (originalTotalPCTime P.E)) p.val = _
  rw [originalTotalTime_PC_coeff_twoZeroExtend a res P]
  exact originalLengthZeroExtend_read (PCDual.GZ.gamma P.q) 2 _ p

#print axioms originalTotalTime_PC_coeff_twoZeroExtend
#print axioms originalTotalTime_PC_coeff_lengthTwo_read
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
