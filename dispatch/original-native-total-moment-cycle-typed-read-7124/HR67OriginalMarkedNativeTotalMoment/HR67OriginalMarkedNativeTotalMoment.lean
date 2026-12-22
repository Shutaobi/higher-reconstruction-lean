import HigherReconstruction.HR67GZOriginalTotalTimeFromVertex
import HigherReconstruction.HR67GZOriginalTimeAggregatePC
import HigherReconstruction.HR67OriginalMarkedListedApplication

/-! On the actual marked PC input P, the sum of its existing degree −2
time loops has signed differential equal to the uncut sum of commutators.
This is an equality in that original PC chart, not a change of Raw map. -/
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

theorem originalTotalTime_PC_grade :
    homogeneous (-2) (chart.values (originalTotalPCTime P.E)) := by
  rw [originalTotalPCTime_coeff]
  exact originalTotalTimeCoefficients_grade P.q

theorem originalTotalTime_eq10_7 :
    letI := P.fin
    (((P.E.differential.pc (none : Option Unit)).space.data.pc.d) (originalTotalPCTime P.E)) =
      originalTotalPCMoment P.E := by
  letI := P.fin
  apply (chart (k:=k) (q:=PCDual.GZ.gamma P.q)).values.injective
  calc
    _ = P.E.d (chart.values (originalTotalPCTime P.E)) :=
      P.E.read_d (none : Option Unit) (originalTotalPCTime P.E)
    _ = P.E.d (originalTotalTimeCoefficients (k:=k) P.q) :=
      congrArg (fun x : (PCDual.GZ.gamma P.q).Path → k => P.E.d x) (originalTotalPCTime_coeff P.E)
    _ = originalUncutMoment (k:=k) P.q Finset.univ :=
      originalTotalTimeCoefficients_d_of_vertex P.q P.E P.time_rule
    _ = _ := (originalTotalPCMoment_coeff P.E).symm

theorem originalTotalMoment_PC_cycle :
    letI := P.fin
    ((P.E.differential.pc (none : Option Unit)).space.data.pc.d) (originalTotalPCMoment P.E) = 0 := by
  letI := P.fin
  apply (chart (k:=k) (q:=PCDual.GZ.gamma P.q)).values.injective
  calc
    _ = P.E.d (chart.values (originalTotalPCMoment P.E)) :=
      P.E.read_d (none : Option Unit) (originalTotalPCMoment P.E)
    _ = P.E.d (originalUncutMoment (k:=k) P.q Finset.univ) :=
      congrArg (fun x : (PCDual.GZ.gamma P.q).Path → k => P.E.d x) (originalTotalPCMoment_coeff P.E)
    _ = 0 := originalUncutMoment_cycle_of_vertex P.q P.E P.time_rule
    _ = _ := (map_zero (chart (k:=k) (q:=PCDual.GZ.gamma P.q)).values).symm

#print axioms originalTotalTime_PC_grade
#print axioms originalTotalTime_eq10_7
#print axioms originalTotalMoment_PC_cycle
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
