import HigherReconstruction.DiagonalSection31CFActualFixedGridExtend31
import HigherReconstruction.OddRoofGridRecovery

/-! The exact original finite quadrature recovers its sigma-fixed
atoms. The cutoff only discards actual terms outside the original word's
tail bound. No fresh series or equality of different completions. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {W : ℕ}
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical

variable [CharZero k] {R : Table P} {js : List (Key I)}

theorem fixedRecover31 (hW : 1 < W) (g : FixedGuard31 W R 0 0) (h : Good W js) :
    extend hW R (letters k js) = R js := by
  funext w
  rw [extend,out_letters,eval_atoms _ _ _ h]
  split
  · rfl
  rename_i hm
  let m := cutoff I W (index js) w.length
  have d : (m:ℤ)+1 ≤ depth W js := by
    by_contra b
    exact hm fun i hi => le_trans (h.le hi) (show depth W js ≤ (m:ℤ) by omega)
  have ht : R js ∈ tail P .fixed (W:ℤ) (depth W js) (index js) := by
    simpa only [add_zero] using g js h
  exact (word_vanish P (tail_mono P d ht) w le_rfl).symm

#print axioms fixedRecover31
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
