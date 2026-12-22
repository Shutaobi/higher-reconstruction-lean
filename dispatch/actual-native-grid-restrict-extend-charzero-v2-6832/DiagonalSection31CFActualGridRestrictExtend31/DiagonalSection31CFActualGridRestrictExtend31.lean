import HigherReconstruction.DiagonalSection31CFActualGridRestrictRun31

/-! The same literal projection commutes with the ORIGINAL `Grid.extend`
on every word of genuine Laurent power series. The finite quadrature
cutoff is unchanged: doubling the native ground letters preserves the
length of the word that supplies the cutoff. -/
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
variable [CharZero k]

theorem restrictExtend31 (hW : 1 < W) (R : Table P) (u : Word k I) :
    restrict P (extend hW R u) = extend hW (fun js => restrict P (R js)) u := by
  funext w
  let m := cutoff I W (out u) w.length
  have h : restrict P (extend hW R u) w = restrict P (eval hW m R u) w := by
    change P.basic.repr ((P.odd.repr.symm (eval hW (cutoff I W (out u) (w.map twice).length)
      R u (w.map twice))).fst) =
      P.basic.repr ((P.odd.repr.symm (eval hW m R u (w.map twice))).fst)
    rw [List.length_map]
  exact h.trans (congrFun (restrictEval31 hW m R u) w)

#print axioms restrictExtend31
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
