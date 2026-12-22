import HigherReconstruction.OddRoofGridLabels
import HigherReconstruction.OddRoofFlowContact
/-! The same table computes both vertices. The all-order equality
is independent of the coalgebra identities and of either external
Dolgushev–Rogers input. The contact statement keeps those assumptions
and the actual marked Hochschild path explicit. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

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
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

open Edge
open Edge.Geometry (sourceKey)
open Graph.Angular (Mon Term specialize)
variable {K : Type*} [Field K] [CharZero k] {G : Geometry K k}
variable {R : Table P} {m n : ℕ}

variable (hw : 1 < W) (g : Certified W R) (hW : 3 < W)
    (first : First W R o) {f : MvPowerSeries I k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)

include hW first hf in
theorem Pure.row (h : Pure W R G) (n : ℕ) :
    (series hw g).pointRow (Weight.source f) n = angularRow P ((G.family P).actual f) n := by
  cases n with
  | zero =>
    exact (series hw g).first_row G
      ((series hw g).singleton (same hw g first) hW hf)
  | succ n => exact h.higher f hw g hW (by omega)

include hW first hf in
theorem Pure.star (h : Pure W R G) :
    (series hw g).star (Weight.source f) = evenPoint P ((G.family P).actual f) := by
  apply ((series hw g).reads_iff _ hW hf).mp
  intro w j
  apply sum_congr rfl
  intro n _
  rw [h.row hw g hW first hf n]

include hW first hf in
theorem Pure.vertex (h : Pure W R G)
    (ext : DR214 P o W) (d : (series hw g).DG o) :
    ((series hw g).comparison ext d).vertex (Weight.source f) =
      evenPoint P ((G.family P).actual f) :=
  h.star hw g hW first hf

open LinearRoof
variable {J : Type} [Fintype J] [DecidableEq J] {y : MvPowerSeries J k}

include first hf in
theorem Pure.contact (h : Pure W R G)
    (L : Unary.Strict (evenWeights k I) (evenWeights k J))
    (ext : DR214 P o W) (dr : DR22 P o W) (d : (series hw g).DG o)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (hy : y ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (path : Joined P .even (W:ℤ) (evenPoint P ((G.family P).actual f))
      (evenPoint P ((G.family P).actual (normalized L y)))) :
    Polar.Contact f y := by
  have big : 3 < W := by omega
  apply (series hw g).through_star L ext dr d (tail_quasi hw g first) large hf hy
  rw [h.star hw g big first hf,h.star hw g big first (normalized_order L hy)]
  exact path

#print axioms Pure.row
#print axioms Pure.star
#print axioms Pure.vertex
#print axioms Pure.contact
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
