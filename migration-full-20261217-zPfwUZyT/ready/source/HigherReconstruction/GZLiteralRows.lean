import HigherReconstruction.GZLiteralAlgebra
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical TensorProduct
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

def du (D : Module.End k (q.Path → k)) : Module.End k (Dual k (Test k I J q)) :=
  chart.values.symm.toLinearMap.comp (D.comp chart.values.toLinearMap)

def coeffFun (D : Module.End k (q.Path → k)) (p : q.Path) :
    Dual k (Test k I J q) →ₗ[k] k :=
  (LinearMap.proj p).comp (D.comp chart.values.toLinearMap)

def row (D : Module.End k (q.Path → k))
    (continuous : ∀ p, @Continuous _ _ (weak k (Test k I J q)) ⊥ (coeffFun D p))
    (p : q.Path) : Test k I J q :=
  (continuous_eval_only (coeffFun D p) (continuous p)).choose

def toTest (D : Module.End k (q.Path → k))
    (continuous : ∀ p, @Continuous _ _ (weak k (Test k I J q)) ⊥ (coeffFun D p)) :
    Module.End k (Test k I J q) := Finsupp.linearCombination k (row D continuous)

theorem row_eval (D : Module.End k (q.Path → k))
    (c : ∀ p, @Continuous _ _ (weak k (Test k I J q)) ⊥ (coeffFun D p))
    (x : Dual k (Test k I J q)) (p : q.Path) :
    x (row D c p) = coeffFun D p x :=
  ((continuous_eval_only (coeffFun D p) (c p)).choose_spec x).symm

theorem du_eq (D : Module.End k (q.Path → k))
    (c : ∀ p, @Continuous _ _ (weak k (Test k I J q)) ⊥ (coeffFun D p))
    (x : Dual k (Test k I J q)) : du D x = transpose (toTest D c) x := by
  apply chart.values.injective
  funext p
  rw [chart_test (transpose _ x),transpose_apply,toTest,test,Finsupp.linearCombination_single,one_smul,row_eval]
  change chart.values (chart.values.symm (D (chart.values x))) p = _
  rw [LinearEquiv.apply_symm_apply]; rfl

theorem square (D : Module.End k (q.Path → k))
    (c : ∀ p, @Continuous _ _ (weak k (Test k I J q)) ⊥ (coeffFun D p))
    (sq : ∀ x, D (D x) = 0) (v : Test k I J q) : toTest D c (toTest D c v) = 0 := by
  apply separated (k:=k)
  intro x
  have h : du D (du D x) = 0 := by
    change chart.values.symm (D (chart.values (chart.values.symm (D (chart.values x))))) = 0
    rw [LinearEquiv.apply_symm_apply,sq,map_zero]
  rw [du_eq D c,du_eq D c] at h
  rw [map_zero]
  exact LinearMap.congr_fun h v

#print axioms du_eq
#print axioms square
end HigherReconstruction.PCDual.GZ.Literal

