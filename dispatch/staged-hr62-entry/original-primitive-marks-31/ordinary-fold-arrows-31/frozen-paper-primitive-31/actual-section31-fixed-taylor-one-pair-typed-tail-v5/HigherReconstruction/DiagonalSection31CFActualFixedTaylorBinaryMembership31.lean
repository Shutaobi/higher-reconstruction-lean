import HigherReconstruction.DiagonalSection31CFActualFixedTaylorCornerReindex31

/-! All finite sums are taken in one typed submodule. These helpers are
purely additive; their membership arguments are separate from the
actual multiplication proof in the native table. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open Finset
open scoped BigOperators
variable {k A : Type} [Field k] [AddCommGroup A] [Module k A]

theorem fixedVertexCornerMem31 (S : Submodule k A) (f : ℕ → ℕ → A) (m : ℕ)
    (h : ∀ i j : ℕ, m ≤ i+j → f i j ∈ S) :
    (∑ i ∈ range m, ∑ j ∈ (range m \ range (m-i)), f i j) ∈ S := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j hj
  have ej := (mem_sdiff.mp hj).2
  simp only [mem_range] at ej
  exact h i j (by omega)

theorem fixedVertexPerturbMem31 (S : Submodule k A) (b : A →ₗ[k] A →ₗ[k] A)
    (v z : A) (p : b (v-z) v ∈ S) (q : b z (v-z) ∈ S) :
    b v v - b z z ∈ S := by
  have e : b v v - b z z = b (v-z) v + b z (v-z) := by
    rw [map_sub,LinearMap.sub_apply,map_sub,sub_add_sub_cancel]
  rw [e]
  exact Submodule.add_mem S p q

#print axioms fixedVertexCornerMem31
#print axioms fixedVertexPerturbMem31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
