import HigherReconstruction.DiagonalSection31CFActualFixedTaylorBinaryPerturb31

/-! Curvature of the precise fixed algebra respects the tail topology,
using the true differential and bracket, not a projection to E₀. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.ContactFormal.Series (Poly)
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open Finset
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {o : Labels I} {W : ℕ}

theorem fixedTaylorCurvatureContinuity31 {M s : ℤ} {v z : Arrays P}
    (hv : v ∈ Pos P .fixed M 1) (hz : z ∈ Pos P .fixed M 1)
    (e : v-z ∈ tail P .fixed M s 1) :
    curvature P .fixed v - curvature P .fixed z ∈ tail P .fixed M s 2 := by
  let b := bracketL (wt true P.g) 1 1 (k:=k)
  have hB (a c : Arrays P) : b a c = br P .fixed 1 1 a c :=
    bracketL_eval _ _ _ _ _
  rw [show curvature P .fixed v = dAt P .fixed 1 v + (2:k)⁻¹ • b v v from by rw [curvature,hB],
    show curvature P .fixed z = dAt P .fixed 1 z + (2:k)⁻¹ • b z z from by rw [curvature,hB],
    add_sub_add_comm,← map_sub,← smul_sub]
  exact Submodule.add_mem _ (tail_d P e)
    (Submodule.smul_mem _ _ (fixedTaylorBinaryPerturb31 hv hz e))

#print axioms fixedTaylorCurvatureContinuity31

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
