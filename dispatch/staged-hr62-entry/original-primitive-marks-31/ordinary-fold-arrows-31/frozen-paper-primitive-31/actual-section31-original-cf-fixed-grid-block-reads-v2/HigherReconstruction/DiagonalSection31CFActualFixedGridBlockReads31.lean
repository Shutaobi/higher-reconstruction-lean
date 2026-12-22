import HigherReconstruction.DiagonalSection31CFActualFixedGridExactPair31

/-! Read the continued odd Taylor on the actual signed atom blocks.
The input uses the same frozen `Grid.inside`. The output reads the same
ordered pair of rows, with their original sign, in the fixed odd
bracket. -/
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

variable [CharZero k] (hW : 1 < W) {R : Table P} (g : FixedGuard31 W R 0 0)
variable {js ks : List (Key I)}

include g in
theorem fixedInsideRead31 (o : Weight.Labels I) (hj : Good W js) (hk : Good W ks) :
    fixedIncoming31 hW R o (letters k js) (letters k ks) = inside hW R o js ks := by
  match js with
  | [] | [_] | _::_::_::_ => rfl
  | [i,j] => exact fixedExactPair31 hW g o (i:=i) (j:=j) (hj i (by simp)) (hj j (by simp)) hk

include g in
theorem fixedOutsideRead31 (hj : Good W js) (hk : Good W ks) :
    fixedOutgoing31 hW R (letters k js) (letters k ks) =
      Weight.χ k (index js - 1) •
        br P .fixed (index js) (index ks) (R js) (R ks) := by
  rw [fixedOutgoing31,out_letters,out_letters,fixedRecover31 hW g hj,
    fixedRecover31 hW g hk]

#print axioms fixedInsideRead31
#print axioms fixedOutsideRead31
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
