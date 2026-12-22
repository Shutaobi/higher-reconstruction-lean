
import HigherReconstruction.GZJetPathAlgebra
import HigherReconstruction.GZJetJacobi
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Jacobi
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}
variable (E : CoefficientDifferential (k:=k) q)

def chosenVertex (i : I) : ZeroArray k q := degreeProjection 0 (chart.values (vertex i))

theorem chosenVertex_value (i : I) (p : PathDegree q 0) :
    chosenVertex (k:=k) (q:=q) i p = if p.val.start=i ∧ p.val.arrows=[] then 1 else 0 := by
  change chart.values (chart.values.symm _) p.val = _
  rw [LinearEquiv.apply_symm_apply]

theorem chosenVertex_grade (i : I) : homogeneous 0 (chart.values (vertex (k:=k) (q:=q) i)) := by
  intro p hp
  rw [vertex,LinearEquiv.apply_symm_apply]
  exact if_neg (fun h => hp (show degree I J q p = 0 by unfold degree; rw [h.2]; rfl))

theorem chosenVertex_idempotent (i : I) :
    zeroMul (chosenVertex (k:=k) (q:=q) i) (chosenVertex i) = chosenVertex i := by
  rw [zeroMul,chosenVertex,extend_project 0 (chosenVertex_grade i)]
  apply congrArg (degreeProjection 0)
  funext p
  have h := product_eq (vertex (k:=k) (q:=q) i) (vertex i) p
  rw [vertex_idem] at h
  exact h.symm

theorem h0Jet_marked (i : I) (n : ℕ) :
    ((h0JetAlg E) ((boundariesZero E).mkQ (chosenVertex i))).val n =
      ((boundariesZero E).map (JetQuotient.cut pathLength n)).mkQ
        (fun p => if p.val.val.start=i ∧ p.val.val.arrows=[] then 1 else 0) := by
  change (h0JetComparison E ((boundariesZero E).mkQ (chosenVertex i))).val n = _
  rw [h0JetClass]
  apply congrArg ((boundariesZero E).map (JetQuotient.cut pathLength n)).mkQ
  funext p
  exact chosenVertex_value i p.val

#print axioms chosenVertex_idempotent
#print axioms h0Jet_marked
end HigherReconstruction.PCDual.GZ.Literal

