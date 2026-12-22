import HigherReconstruction.HR67ActualFirstVisitGradedContraction
import HigherReconstruction.GZLiteralDifferential

/-! §6.3 on the literal original E, both at the original marked vertex
and uniformly in the choice of original vertex. This uses its actual
h-adjoined differential and deletion map on the same path model. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

def originalNativeFirstVisitCorrected (E : CoefficientDifferential (k:=k) (gamma q)) (e : I) :
    Module.End k ((E.differential.algebra e).pointed.corners.pieces.Total) :=
  (E.differential.pathChart e).model.nativeFirstVisitCorrected

theorem originalNativeFirstVisitCorrected_graded_contract
    (E : CoefficientDifferential (k:=k) (gamma q)) (e : I) (n : ℤ)
    (x : (E.differential.algebra e).pointed.corners.pieces.Total) :
    let D := (E.differential.algebra e).pointed
    let M := (E.differential.pathChart e).model
    x ∈ D.bar.C n → M.project.f x = 0 →
      D.bar.d (D.corners.pieces.nativeDegreePart (n-1) (originalNativeFirstVisitCorrected E e x)) +
        D.corners.pieces.nativeDegreePart n (originalNativeFirstVisitCorrected E e (D.bar.d x)) = x :=
  fun hx hk => (E.differential.pathChart e).model.nativeFirstVisitCorrected_graded_contract x hx hk

theorem originalNativeFirstVisitCorrected_graded_fill
    (E : CoefficientDifferential (k:=k) (gamma q)) (e : I) (n : ℤ)
    (x : (E.differential.algebra e).pointed.corners.pieces.Total) :
    let D := (E.differential.algebra e).pointed
    let M := (E.differential.pathChart e).model
    x ∈ D.bar.C n → M.project.f x = 0 → D.bar.d x = 0 →
      ∃ y ∈ D.bar.C (n-1), M.project.f y = 0 ∧ D.bar.d y = x :=
  fun hx hk hd => (E.differential.pathChart e).model.nativeFirstVisitCorrected_graded_fill x hx hk hd

#print axioms originalNativeFirstVisitCorrected_graded_contract
#print axioms originalNativeFirstVisitCorrected_graded_fill
end HigherReconstruction.PCDual.GZ.Literal
end
