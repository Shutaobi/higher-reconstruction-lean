import HigherReconstruction.D5GeoAngularDirect
import HigherReconstruction.OddRoofPolyContact
/-! The one normalized pair at the integer cutoff W = 13. Neither a
comparison map nor an inverse to the filtered HKR map is manufactured. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.DiagonalMixed
open HigherReconstruction.OddRoof.DiscChart
open LinearRoof Graph.Angular

namespace FixedComparison
universe u v w
variable {k : Type u} [Field k] [CharZero k]
  {I J : Type v} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {L : Type w} [Field L]
  (G : LaurentRoof.Edge.Geometry L k)
  (T : Palette k I) (R : Palette k J)
  {h : MvPowerSeries I k} {h' : MvPowerSeries J k}
  {b : I → MvPowerSeries I k} {b' : J → MvPowerSeries J k}
  (hc : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
  (hc' : h' ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
  (e : (G.family T).A4) (e' : (G.family R).A4)
  (dr : DRComponentInput k I)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 10000

open DiscChart.Weight PolyComparison
variable {o : Labels I}

include hc hc' in
theorem at_thirteen (three : Fintype.card I = 3)
    (Z : Strict (oddWeights k I) (oddWeights k J))
    (same : AllCuts G T R h h' Z)
    (Q : Comparison T o 13) (inj : Function.Injective Q.pi₀)
    (src : Q.vertex (source h) = evenPoint T ((G.family T).actual h))
    (dst : Q.vertex (source (normalized (downstairs Z) h')) =
      evenPoint T ((G.family T).actual (normalized (downstairs Z) h'))) :
    Polar.Contact h h' := by
  have pair := (same.2.2.2.2 13 le_rfl).2
  exact via_components (downstairs Z) T ((G.family T).actual h)
    ((G.family T).actual (normalized (downstairs Z) h')) Q inj
    (arity_bound three (n:=13) le_rfl) hc hc' src dst pair

include e e' dr in
theorem bare_at_thirteen (three : Fintype.card I = 3) (cos : Graph.COS41.{u,max u v} k)
    (q : (G.family T).Cross (G.family R) h h' true)
    (Q : Comparison T o 13) (inj : Function.Injective Q.pi₀)
    (src : Q.vertex (source h) = evenPoint T ((G.family T).actual h))
    (dst :
      let A := (G.family T).source h hc
      let B := (G.family R).source h' hc'
      let g := normalized (downstairs (A.odd_input B q).odd.toStrict) h'
      Q.vertex (source g) = evenPoint T ((G.family T).actual g)) :
    Polar.Contact h h' :=
  at_thirteen G T R hc hc' three _ (bare G T R hc hc' e e' dr three cos q) Q inj src dst

end FixedComparison
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
