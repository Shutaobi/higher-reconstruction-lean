import HigherReconstruction.HHAngularRoofLink
/-! No input about the graph's square, a marked period, local matrices,
or linear substitution: start with a common angular family on each side
and an actual unmarked dg zigzag. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
universe u v z z'
variable {k : Type u} {I J : Type v} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CharZero k]
set_option maxHeartbeats 1250000
namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LinearRoof
open Graph.Angular DiagonalMixed
variable {K : Type z} [Field K] {K' : Type z'} [Field K']
    {T : Palette k I} {R : Palette k J}
    (D : Family K T) (D' : Family K' R)
    {h : MvPowerSeries I k} {h' : MvPowerSeries J k}
    {b : I → MvPowerSeries I k} {b' : J → MvPowerSeries J k}
    (e : D.A4) (e' : D'.A4)
    (hc : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hc' : h' ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    {d : Bool} {M : ℤ}

def AngularLink (d : Bool) (M : ℤ) (h : MvPowerSeries I k) (h' : MvPowerSeries J k) : Prop :=
  ∃ L, Linked T R (D.actual h) (D'.actual h') M L ∧
    (d = true → ∃ P, Signed T R (D.actual h) (D'.actual h') M P ∧ downstairs P = L)

include e hc hc' in
theorem by_strict
    (q : Graph.StrictRoute (T.u,0) (R.u,0) (Unfold.wt d T.g) (Unfold.wt d R.g)
      (operations T (D.actual h) d) (operations R (D'.actual h') d))
    (dr : d = true → DRComponentInput k I)
    (large : 3*((Fintype.card I:ℤ)+1) < M) :
    AngularLink D D' d M h h' := by
  apply linked_route T R (D.actual h) (D'.actual h') M q dr large (D.square e h)
  · rintro rfl
    exact (D.source h hc).even_input (D'.source h' hc') q.arrow
  · rintro rfl
    exact (D.source h hc).odd_input (D'.source h' hc') q.arrow

include e e' hc hc' in
theorem by_geometry
    (s : Splits h b) (s' : Splits h' b') (u : Deep b) (u' : Deep b')
    (z : PointRecovery.Morita.Zigzag (HigherReconstruction.Characteristic.K.HExt.model b d) (HigherReconstruction.Characteristic.K.HExt.model b' d))
    (ku : Graph.UnitalUniqueness k I J d)
    (dr : d = true → DRComponentInput k I)
    (large : 3*((Fintype.card I:ℤ)+1) < M) :
    AngularLink D D' d M h h' := by
  obtain ⟨q⟩ := D.unmarked D' e e' hc hc' s s' u u' z ku
  exact by_strict D D' e hc hc' q dr large

#print axioms by_strict
#print axioms by_geometry
end LinearRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
