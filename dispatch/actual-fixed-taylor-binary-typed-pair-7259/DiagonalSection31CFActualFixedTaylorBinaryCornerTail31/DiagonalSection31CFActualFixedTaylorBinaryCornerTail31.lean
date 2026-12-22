import HigherReconstruction.DiagonalSection31CFActualFixedTaylorBinaryPairTail31
import HigherReconstruction.DiagonalSection31CFActualFixedTaylorBinaryMembership31

/-! The omitted interactions are precisely those beyond the fixed
Taylor cutoff. The original array operation is reused without
unfolding its word carrier when summing. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open Finset
open scoped BigOperators
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
variable {P : Palette k I}

theorem fixedTaylorBinaryCornerTail31 {M : ℤ} (B : ℕ → Arrays P)
    (hb : ∀ i : ℕ, B i ∈ tail P .fixed M (i:ℤ) 1) (m : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ (range m \ range (m-i)), fixedVertexBinary31 P (B i) (B j))
      ∈ tail P .fixed M (m:ℤ) 2 := by
  have atPair (i j : ℕ) (h : m ≤ i+j) :
      fixedVertexBinary31 P (B i) (B j) ∈ tail P .fixed M (m:ℤ) 2 := by
    have e : (m:ℤ) ≤ (i:ℤ)+(j:ℤ) := by exact_mod_cast h
    exact tail_mono P e (fixedVertexBinary_pairTail31 (hb i) (hb j))
  exact fixedVertexCornerMem31 (tail P .fixed M (m:ℤ) 2)
    (fun i j => fixedVertexBinary31 P (B i) (B j)) m atPair

#print axioms fixedTaylorBinaryCornerTail31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
