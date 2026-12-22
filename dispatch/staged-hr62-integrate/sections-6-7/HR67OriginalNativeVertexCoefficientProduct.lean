import HigherReconstruction.GZJetPathBilin
import HigherReconstruction.GZLiteralRing

/-! Multiplying by the literal native vertex selects the initial
or terminal endpoint in the original path coefficient product. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open CompletedPathProduct (sumCuts_only_first sumCuts_only_last)
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

theorem originalNativeVertex_coeffProd_left (i : I) (x : q.Path → k) (p : q.Path) :
    prod (chart.values (vertex (k:=k) (q:=q) i)) x p =
      if p.start = i then x p else 0 := by
  have hx : full q x p.start p.arrows = x p := by rw [full, dif_pos p.valid]
  rw [prod, CompletedPathProduct.mul, sumCuts_only_first]
  · rw [full_vertex]
    change (if p.start = i ∧ ([] : List J) = [] then (1 : k) else 0) *
      full q x p.start p.arrows = _
    rw [hx]
    by_cases hp : p.start = i <;> simp [hp]
  · intro l r hl
    rw [full_vertex, if_neg (fun h => hl h.2), zero_mul]

theorem originalNativeVertex_coeffProd_right (i : I) (x : q.Path → k) (p : q.Path) :
    prod x (chart.values (vertex (k:=k) (q:=q) i)) p =
      if finish q p.start p.arrows = i then x p else 0 := by
  have hx : full q x p.start p.arrows = x p := by rw [full, dif_pos p.valid]
  rw [prod, CompletedPathProduct.mul, sumCuts_only_last]
  · rw [hx, full_vertex]
    by_cases hp : finish q p.start p.arrows = i <;> simp [hp]
  · intro l r hr
    rw [full_vertex, if_neg (fun h => hr h.2), mul_zero]

#print axioms originalNativeVertex_coeffProd_left
#print axioms originalNativeVertex_coeffProd_right
end HigherReconstruction.PCDual.GZ.Literal
