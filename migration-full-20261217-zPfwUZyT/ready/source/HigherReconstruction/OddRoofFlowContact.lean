import HigherReconstruction.OddRoofFlowDR
import HigherReconstruction.OddRoofPolyContact
/-! Exact remaining endpoint version. The two equalities below are
full Taylor evaluations, not consequences of the scalar HKR test.
A marked path can be used instead of a second literal equality. -/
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
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open LinearRoof DiscChart.Weight

namespace Series
variable {J : Type} [Fintype J] [DecidableEq J]
variable (T : Series P W)
    (L : Unary.Strict (evenWeights k I) (evenWeights k J))
    {f : MvPowerSeries I k} {h : MvPowerSeries J k}

theorem through_star (ext : DR214 P o W) (dr : DR22 P o W) (g : T.DG o)
    (hk : Cut.TailQuasi P W T.first)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (f₃ : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (h₃ : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (path : Joined P .even (W:ℤ) (T.star (source f)) (T.star (source (normalized L h)))) :
    Polar.Contact f h := by
  have hW : 3 < W := by omega
  exact manuscript_contact L (o:=o) (W:=W) (by omega)
    (T.reflect ext dr g hk (source_point o hW f₃)
      (source_point o hW (normalized_order L h₃)) path)

theorem through_marked (ext : DR214 P o W) (dr : DR22 P o W) (g : T.DG o)
    (hk : Cut.TailQuasi P W T.first)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (f₃ : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (h₃ : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    {X Y : Arrays P} (left : T.star (source f) = X) (path : Joined P .even (W:ℤ) X Y)
    (right : Relation.EqvGen (Edge P .even (W:ℤ)) Y (T.star (source (normalized L h)))) :
    Polar.Contact f h := by
  have hW : 3 < W := by omega
  apply T.through_star L ext dr g hk large f₃ h₃
  rw [left]
  exact ⟨path.1,T.takes ext g (source_point o hW (normalized_order L h₃)),
    .trans _ _ _ path.2.2 right⟩

#print axioms through_star
#print axioms through_marked
end Series
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
