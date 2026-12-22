import HigherReconstruction.OddRoofGridTest

/-! These are the same source bracket, ordered blocks, shuffles and
quadratures used in the original Grid test. Only the OUTPUT differential
and bracket are taken in the literal sigma-fixed odd complex. The input
`R` is the original table, not an even Series with a coerced estimate. -/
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

open scoped BigOperators
variable (hW : 1 < W) (R : Table P) (o : Weight.Labels I) [CharZero k]

def fixedIncoming31 (u v : Word k I) : Arrays P :=
  match u with
  | [x,y] => extend hW R (combine o x y :: v)
  | _ => 0

def fixedOutgoing31 (u v : Word k I) : Arrays P :=
  Weight.χ k (out u - 1) • br P .fixed (out u) (out v) (extend hW R u) (extend hW R v)

def fixedRaw31 {n : ℕ} (x : Fin n → Letter k I) : Arrays P :=
  (dAt P .fixed (out (List.ofFn x)) (extend hW R (List.ofFn x)) +
    (2:k)⁻¹ • (∑ s : Finset (Fin n), koszul x s •
      fixedOutgoing31 hW R (part x s) (part x sᶜ))) -
    ∑ s : Finset (Fin n), koszul x s • fixedIncoming31 hW R o (part x s) (part x sᶜ)

#print axioms fixedIncoming31
#print axioms fixedOutgoing31
#print axioms fixedRaw31
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
