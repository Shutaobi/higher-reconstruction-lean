import HigherReconstruction.OddRoofGridDensity

/-! The signed adjacent exchange for any actual Grid table with its
existing Flip proof; avoiding `Series.Swap` avoids assuming an even
target for the odd rule. The finite key cutoff does not move. -/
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

variable {R : Table P} (hW : 1 < W)

theorem fixedExtendSwap31 (h : Flip W R) (u v : Word k I) (a b : Letter k I) :
    extend hW R (u++a::b::v) =
      Weight.χ k (shift a * shift b) • extend hW R (u++b::a::v) := by
  funext w
  let m := cutoff I W (out (u++b::a::v)) w.length
  change eval hW (cutoff I W (out (u++a::b::v)) w.length) R (u++a::b::v) w =
    (Weight.χ k (shift a * shift b) • eval hW m R (u++b::a::v)) w
  rw [out_flip]
  exact congrFun (h.eval hW u v a b m) w

#print axioms fixedExtendSwap31
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
