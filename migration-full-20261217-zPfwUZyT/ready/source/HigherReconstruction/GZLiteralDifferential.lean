import HigherReconstruction.GZLiteralCoeff
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical TensorProduct
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

/-- Exact coefficient-level input for the continuous Ginzburg differential.
All equations are on the literal completed path functions. -/
structure CoefficientDifferential (q : GradedQuiver I J) where
  d : Module.End k (q.Path → k)
  continuous : ∀ p, @Continuous _ _ (weak k (Test k I J q)) ⊥ (coeffFun d p)
  sq : ∀ x, d (d x) = 0
  grade : Grade d
  leibniz : ∀ x y, d (prod x y) = prod (d x) y + prod (signed x) (d y)

namespace CoefficientDifferential
variable (E : CoefficientDifferential (k:=k) q)

abbrev discreteModel :=
  discrete k I J q (toTest E.d E.continuous) (square E.d E.continuous E.sq)
    (toTest_grade E.d E.continuous E.grade)

theorem d_coeff (x : Dual k (Test k I J q)) :
    chart.values (E.discreteModel.pc.d x) = E.d (chart.values x) := by
  change chart.values (transpose (toTest E.d E.continuous) x) = _
  rw [← du_eq,du]
  exact chart.values.apply_symm_apply _

theorem sign_coeff (x : Dual k (Test k I J q)) :
    chart.values (transpose E.discreteModel.sign x) = signed (chart.values x) := by
  funext p
  rw [chart_test,transpose_apply,E.discreteModel.sign_on (test_grade k I J q p),map_smul]
  rfl

theorem coeff_mul (x y : Dual k (Test k I J q)) :
    chart.values (convolution x y) = prod (chart.values x) (chart.values y) :=
  funext (product_eq x y)

theorem deriv (x y : Dual k (Test k I J q)) :
    E.discreteModel.pc.d (convolution x y) =
      convolution (E.discreteModel.pc.d x) y +
        convolution (transpose E.discreteModel.sign x) (E.discreteModel.pc.d y) := by
  apply chart.values.injective
  rw [d_coeff,coeff_mul,map_add,coeff_mul,coeff_mul,d_coeff,d_coeff,sign_coeff]
  exact E.leibniz _ _

theorem cutter (v : Test k I J q) :
    delta (E.discreteModel.d v) = (E.discreteModel.tensor E.discreteModel).d (delta v) := by
  apply pair_ext
  intro x y
  change E.discreteModel.pc.d (convolution x y) v =
    ((E.discreteModel.tensor E.discreteModel).pc.d (pairing x y)) (delta v)
  rw [deriv,completed_d_apply]
  rfl

def differential : Differential (k:=k) q :=
  ⟨toTest E.d E.continuous,square _ _ E.sq,toTest_grade _ _ E.grade,E.cutter⟩

theorem read_d (e : I) (x : Dual k (Test k I J q)) :
    (E.differential.pathChart e).values (((E.differential.pc e).space.data.pc.d) x) =
      E.d (chart.values x) := E.d_coeff x

#print axioms cutter
#print axioms read_d
end CoefficientDifferential
end HigherReconstruction.PCDual.GZ.Literal

