import HigherReconstruction.GJSolve
import HigherReconstruction.GJLetter

/-!
# The completed Jacobian ideal lies in the actual image, not only its closure
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

variable [Fintype J] {W : Series k J} (G : Gamma (bouquet J) W)

theorem left_rule {x : PathArray k J} (hx : x ∈ G.gr.C 0) (y : PathArray k J) :
    G.gr.d (G.ambient.mul x y) = G.ambient.mul x (G.gr.d y) := by
  rw [G.ambient.deriv hx,closed G hx,map_zero,LinearMap.zero_apply,zero_add]
  simp [Discrete.parity]

theorem right_rule {y : PathArray k J} (hy : y ∈ G.gr.C 0) {x : PathArray k J}
    (hx : x ∈ G.gr.C (-1)) :
    G.gr.d (G.ambient.mul x y) = G.ambient.mul (G.gr.d x) y := by
  rw [G.ambient.deriv hx,closed G hy,map_zero,smul_zero,add_zero]

theorem boundary_ideal : ClosedIdeal (order J) (boundaries G) where
  graded := fun _ h => grade_boundary G h
  left := by
    intro P Q hp hq
    obtain ⟨b,hb,rfl⟩ := (mem_boundary G Q).mp hq
    have hx := realize_mem G (readList k J P)
    refine (mem_boundary G _).mpr ⟨_,G.ambient.weight hx hb,?_⟩
    rw [left_rule G hx,series_product,series_realize hp]
  right := by
    intro P Q hp hq
    obtain ⟨b,hb,rfl⟩ := (mem_boundary G P).mp hp
    have hy := realize_mem G (readList k J Q)
    refine (mem_boundary G _).mpr ⟨_,G.ambient.weight hb hy,?_⟩
    rw [right_rule G hy hb,series_product,series_realize hq]
  closed := image_closed G

theorem jac_le_boundary : jac (order J) W ≤ boundaries G := by
  apply jac_le (boundary_ideal G)
  intro a
  exact (mem_boundary G _).mpr ⟨_,star_grade G a,gradient_eq G a⟩

#print axioms boundary_ideal
#print axioms jac_le_boundary
end HigherReconstruction.PCDual.GZ.Jacobi
