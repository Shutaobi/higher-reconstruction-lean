import HigherReconstruction.D5GeoAngularFixed
/-! The two Koszul columns are passed without changing the ground field. -/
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

include e e' dr in
theorem geometry (three : Fintype.card I = 3)
    (s : Splits h b) (s' : Splits h' b') (u : Deep b) (u' : Deep b')
    (z : PointRecovery.Morita.Zigzag (Characteristic.K.HExt.model b true)
      (Characteristic.K.HExt.model b' true))
    (ku : Graph.UnitalUniqueness k I J true) :
    let A := (G.family T).source h hc
    let B := (G.family R).source h' hc'
    ∃ q : A.UnitalComparison B true, AllCuts G T R h h'
      ((A.odd_input B q.arrow).odd.toStrict) := by
  intro A B
  obtain ⟨q⟩ := (G.family T).unmarked (G.family R) e e' hc hc' s s' u u' z ku
  refine ⟨q,normalize G T R hc' _ (fun n hn => ?_)⟩
  exact signed_comparison T R ((G.family T).actual h) ((G.family R).actual h')
    (A.odd_input B q.arrow) q.strict dr (arity_bound three hn) ((G.family T).square e h)

include e e' dr in
theorem bare (three : Fintype.card I = 3) (cos : Graph.COS41.{u,max u v} k)
    (q : (G.family T).Cross (G.family R) h h' true) :
    let A := (G.family T).source h hc
    let B := (G.family R).source h' hc'
    AllCuts G T R h h' ((A.odd_input B q).odd.toStrict) := by
  intro A B
  refine normalize G T R hc' _ (fun n hn => ?_)
  exact bare_odd (G.family T) (G.family R) e e' hc hc' cos q dr (arity_bound three hn)

end FixedComparison
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
