import HigherReconstruction.DiagonalSection31CFActualFixedTaylorBinaryCornerTail31

/-! The original derived tail estimate now applies the typed finite
support leaf after once expanding the exact fixed bracket linearly. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open Finset
open scoped BigOperators
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
variable {P : Palette k I}

theorem fixedTaylorBinaryTruncation31 {M : ℤ} (B : ℕ → Arrays P)
    (hb : ∀ i : ℕ, B i ∈ tail P .fixed M (i:ℤ) 1) (m : ℕ) :
    fixedVertexBinary31 P (∑ i ∈ range m, B i) (∑ j ∈ range m, B j) -
      ∑ t ∈ range m, ∑ i ∈ range (t+1), fixedVertexBinary31 P (B i) (B (t-i))
      ∈ tail P .fixed M (m:ℤ) 2 := by
  let b : Arrays P →ₗ[k] Arrays P →ₗ[k] Arrays P := fixedVertexBinary31 P
  let f : ℕ → ℕ → Arrays P := fun i j => b (B i) (B j)
  have read : b (∑ i ∈ range m, B i) (∑ j ∈ range m, B j) =
      ∑ i ∈ range m, ∑ j ∈ range m, f j i := by
    simp only [map_sum,LinearMap.sum_apply,f]
  have e := fixedTaylorCornerReindex31 f m
  have h : (∑ i ∈ range m, ∑ j ∈ (range m \ range (m-i)), f i j) ∈
      tail P .fixed M (m:ℤ) 2 := fixedTaylorBinaryCornerTail31 B hb m
  change b (∑ i ∈ range m, B i) (∑ j ∈ range m, B j) -
    ∑ t ∈ range m, ∑ i ∈ range (t+1), f i (t-i) ∈ tail P .fixed M (m:ℤ) 2
  rw [read,e]
  exact h

#print axioms fixedTaylorBinaryTruncation31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
