import HigherReconstruction.PeifferCechAction
import HigherReconstruction.PeifferCechQuotient
import HigherReconstruction.PeifferSupport

/-! # Explicit local-duality coefficient space on the geometric reduced algebra -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
open PowerSeries IsLocalRing
universe u
variable {k A T : Type u} [Field k] [Ring A] [Algebra k A]
  [CommRing T] [Algebra k T] [Algebra T A] [IsScalarTower k T A]
  [IsLocalRing T] [IsAdicComplete (maximalIdeal T) T] {t : T} (ht : t ∈ maximalIdeal T)


variable [IsNoetherianRing T] [Module.Finite T A]
  [Module.Finite k (A ⧸ fibre k A t)]

def explicitChart (ht : t ∈ maximalIdeal T)
    (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))) :
    Chart k (construct (k:=k) (A:=A) ht).R := by
  letI := parameterAlgebra k A ht
  letI := compatible (k:=k) (A:=A) ht
  letI : Module.Finite (O k) (Red k A) :=
    Module.Finite.of_basis (construct (k:=k) (A:=A) ht).chart.basis
  exact Cech.actual (k:=k) (R:=Red k A) res

theorem T_eq (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))) :
    (explicitChart (A:=A) ht res).T = T := rfl

theorem H_eq (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))) :
    (explicitChart (A:=A) ht res).H = Principal k (construct (k:=k) (A:=A) ht).R := rfl

def reduction (ht : t ∈ maximalIdeal T) :
    let _ := parameterAlgebra k A ht
    Principal k A ≃ₗ[O k] Principal k (construct (k:=k) (A:=A) ht).R := by
  letI := parameterAlgebra k A ht
  letI := compatible (k:=k) (A:=A) ht
  letI : Module.Finite k (A ⧸ atX k A) := by rw [fibre_eq ht]; infer_instance
  letI := CompletedBarFiniteAdic.finite_complete_maximal (R:=T) A
  exact Parameter.Quotient.reduction
    (separated_of_base (maximalIdeal T) t ht (scalar_X (k:=k) (A:=A) ht))

#print axioms explicitChart
#print axioms reduction
end HigherReconstruction.ResidueDual.Series

