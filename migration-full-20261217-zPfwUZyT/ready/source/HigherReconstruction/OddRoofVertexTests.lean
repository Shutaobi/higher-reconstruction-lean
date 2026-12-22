import HigherReconstruction.OddRoofVertexContact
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


variable {J : Type} [Fintype J] [DecidableEq J] {y : MvPowerSeries J k}

include first g hf hfli a in
theorem Pure.contact_direct (h : Pure W R G)
    (L : Unary.Strict (evenWeights k I) (evenWeights k J))
    (dr : DR22 P o W)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (hy : y ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (path : Joined P .even (W:ℤ) (evenPoint P ((G.family P).actual f))
      (evenPoint P ((G.family P).actual (normalized L y)))) :
    Polar.Contact f y := by
  have big : 3 < W := by omega
  apply (series hw g).through_direct L dr (dg_of_test hw g hfli a) (tail_quasi hw g first)
    large hf hy
  rw [h.star hw g big first hf,h.star hw g big first (normalized_order L hy)]
  exact path

include first g hf in
theorem Sym.contact_direct (e : Test hw (Sym.average R) o) (h : Pure W R G)
    (L : Unary.Strict (evenWeights k I) (evenWeights k J))
    (dr : DR22 P o W)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (hy : y ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (path : Joined P .even (W:ℤ) (evenPoint P ((G.family P).actual f))
      (evenPoint P ((G.family P).actual (normalized L y)))) :
    Polar.Contact f y := by
  have big : 3 < W := by omega
  apply (series hw (Sym.certified g)).through_direct L dr (Sym.dg hw g e)
    (tail_quasi hw (Sym.certified g) (Sym.first first)) large hf hy
  rw [Sym.exact_star hw g first hf h big,Sym.exact_star hw g first (normalized_order L hy) h big]
  exact path

#print axioms Pure.contact_direct
#print axioms Sym.contact_direct
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
