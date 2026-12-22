import HigherReconstruction.GZLiteralTest
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical TensorProduct
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

def coordinate : Dual k (Test k I J q) →ₗ[k] (q.Path → k) where
  toFun x p := x (test k I J q p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinate_lc (c : q.Path → k) :
    coordinate (Finsupp.linearCombination k c) = c := by
  funext p
  simp [coordinate,test,Finsupp.linearCombination_single]

theorem coordinate_inj :
    Function.Injective (coordinate (k:=k) (q:=q)) := by
  intro x y h
  apply Finsupp.lhom_ext
  intro p a
  have H : x (test k I J q p) = y (test k I J q p) := congrFun h p
  have e : Finsupp.single p a = a • test k I J q p := by simp [test,Finsupp.smul_single]
  rw [e,map_smul,map_smul,H]

def chart : Chart k (Test k I J q) q.Path where
  values := LinearEquiv.ofBijective coordinate
    ⟨coordinate_inj,fun c => ⟨Finsupp.linearCombination k c,coordinate_lc c⟩⟩
  cont p := eval_continuous (test k I J q p)

theorem chart_test (x : Dual k (Test k I J q)) (p : q.Path) :
    chart.values x p = x (test k I J q p) := rfl

theorem chart_basis (p : q.Path) : chart.basis (k:=k) p = test k I J q p := by
  apply separated (k:=k)
  intro x
  exact (chart.value x p).trans (chart_test x p)

theorem chart_grade {D : Discrete k (Test k I J q)}
    (hd : D.C = inDegree k I J q) (n : ℤ) (x : Dual k (Test k I J q)) (hx : x ∈ D.pc.C n)
    (p : q.Path) (h : degree I J q p ≠ n) : chart.values x p = 0 := by
  have hp : test k I J q p ∈ D.C (degree I J q p) := hd ▸ test_grade k I J q p
  exact hx _ h _ hp

#print axioms chart_basis
#print axioms chart_grade
end HigherReconstruction.PCDual.GZ.Literal

