import HigherReconstruction.HR67GZOriginalTotalTimeFromVertex
import HigherReconstruction.HR67OriginalMarkedListedApplication

/-! The moment's actual boundary is in degree −1, represented by
the original degree −2 time element. The degree-zero quotient
used by the old End algebra is not the boundary target here. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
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

theorem originalMoment_degreeNegOne_boundary :
    letI := P.fin
    degreeProjection (-1) (originalUncutMoment (k:=k) P.q Finset.univ) ∈
      LinearMap.range (restrictedDifferential P.E (-2)) := by
  letI := P.fin
  let z := originalTotalTimeCoefficients (k:=k) P.q
  have hz : homogeneous (-2) z := originalTotalTimeCoefficients_grade P.q
  refine ⟨degreeProjection (-2) z, ?_⟩
  change degreeProjection (-1) (P.E.d (extendLinear (-2) (degreeProjection (-2) z))) = _
  rw [extend_project (-2) hz, originalTotalTimeCoefficients_d_of_vertex P.q P.E P.time_rule]

#print axioms originalMoment_degreeNegOne_boundary
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
