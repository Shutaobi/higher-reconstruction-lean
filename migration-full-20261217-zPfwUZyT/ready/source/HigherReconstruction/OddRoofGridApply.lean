import HigherReconstruction.OddRoofGridTest
import HigherReconstruction.OddRoofFlowInterval
/-! Separate the vertex-only input for a purely angular MC point
from the interval input for reflecting a marked connected component. -/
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

open LinearRoof
variable (hw : 1 < W) (g : Certified W R) (first : First W R o)
    (hfli : Flip W R) (a : Test hw R o) {f : MvPowerSeries I k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)

include first hfli a g hf in
theorem Pure.mc (h : Pure W R G) (hW : 3 < W) (ext : DR214Vertex P o W) :
    MC P .even (W:ℤ) (evenPoint P ((G.family P).actual f)) := by
  rw [← h.star hw g hW first hf]
  exact (series hw g).takes_vertex ext (dg_of_test hw g hfli a) (Weight.source_point o hW hf)

variable {J : Type} [Fintype J] [DecidableEq J] {y : MvPowerSeries J k}

include first hfli a g hf in
theorem Pure.from_tests (h : Pure W R G)
    (L : Unary.Strict (evenWeights k I) (evenWeights k J))
    (ext : DR222Interval P o W) (dr : DR22 P o W)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (hy : y ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (path : Joined P .even (W:ℤ) (evenPoint P ((G.family P).actual f))
      (evenPoint P ((G.family P).actual (normalized L y)))) :
    Polar.Contact f y :=
  h.contact hw g first hf L ext.legacy dr (dg_of_test hw g hfli a) large hy path

#print axioms Pure.mc
#print axioms Pure.from_tests
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
