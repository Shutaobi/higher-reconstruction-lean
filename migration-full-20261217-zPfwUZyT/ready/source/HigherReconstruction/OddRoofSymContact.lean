import HigherReconstruction.OddRoofSymDiagonal
import HigherReconstruction.OddRoofSymFlip
import HigherReconstruction.OddRoofGridApply
/-! The ordered family supplies its original angular geometry,
while the test is on the explicitly averaged signed table. No
equality on arbitrary mixed inputs is imposed between them. -/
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

namespace Sym
open Equiv
variable {n : ℕ} {i j u₀ v₀ : Fin n} {π : Equiv.Perm (Fin n)}
  {d : Fin n → ℤ} {X : Fin n → Key I} {R : Table P}

open Edge LinearRoof
variable [CharZero k] {K : Type*} [Field K] {G : Geometry K k}
  (hw : 1 < W) (g : Certified W R) (h₁ : First W R o) (e : Test hw (average R) o)

theorem dg (e : Test hw (average R) o) : (series hw (certified g)).DG o :=
  dg_of_test hw (certified g) (flip R W) e

variable {f : MvPowerSeries I k} (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)

include h₁ hf in
theorem angular (h : Pure W R G) (hW : 3 < W) (n : ℕ) :
    (series hw (certified g)).pointRow (Weight.source f) n =
      angularRow P ((G.family P).actual f) n :=
  (point_row hw g _ n).trans (h.row hw g hW h₁ hf n)

include h₁ hf in
theorem exact_star (h : Pure W R G) (hW : 3 < W) :
    (series hw (certified g)).star (Weight.source f) =
      evenPoint P ((G.family P).actual f) :=
  (star hw g _).trans (h.star hw g hW h₁ hf)

include h₁ hf e g in
theorem mc (h : Pure W R G) (hW : 3 < W) (ext : DR214Vertex P o W) :
    MC P .even (W:ℤ) (evenPoint P ((G.family P).actual f)) := by
  rw [← exact_star hw g h₁ hf h hW]
  exact (series hw (certified g)).takes_vertex ext (dg hw g e) (Weight.source_point o hW hf)

variable {J : Type} [Fintype J] [DecidableEq J] {y : MvPowerSeries J k}

include h₁ hf e g in
theorem contact (h : Pure W R G)
    (L : Unary.Strict (evenWeights k I) (evenWeights k J))
    (ext : DR222Interval P o W) (dr : DR22 P o W)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (hy : y ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (path : Joined P .even (W:ℤ) (evenPoint P ((G.family P).actual f))
      (evenPoint P ((G.family P).actual (normalized L y)))) :
    Polar.Contact f y := by
  have big : 3 < W := by omega
  apply (series hw (certified g)).through_star L ext.legacy dr (dg hw g e)
    (tail_quasi hw (certified g) (first h₁)) large hf hy
  rw [exact_star hw g h₁ hf h big,exact_star hw g h₁ (normalized_order L hy) h big]
  exact path

#print axioms dg
#print axioms angular
#print axioms exact_star
#print axioms mc
#print axioms contact
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
