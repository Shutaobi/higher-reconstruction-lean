import HigherReconstruction.HHBarUnmarkMiddle
import HigherReconstruction.PeifferCountStep
import HigherReconstruction.PeifferCountExternal
/-! The already chosen angular models serve directly as the two minimal
algebras. Move the actual left map, with its exact coefficient frame,
along the dg zigzag and compare over the sole right-hand target.
No third minimal algebra and no choice of a new cohomology basis. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular.Family
open ContactDescent.Small ContactDescent.Small.Bridge
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita Characteristic.Unfold
open Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
universe u v
variable {k I J : Type} [Field k] [CharZero k] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {A : Type u} {B : Type v} [Field A] [Field B]
  {T : Palette k I} {S : Palette k J}
  (D : Family A T) (E : Family B S)
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 7500

theorem cross_on_graphs (s : D.A4) (t : E.A4)
    {f : MvPowerSeries I k} {g : MvPowerSeries J k}
    {b : I → MvPowerSeries I k} {c : J → MvPowerSeries J k} {e : Bool}
    (p : Splits f b) (q : Splits g c) (x : Deep b) (y : Deep c)
    (z : Zigzag (HExt.model b e) (HExt.model c e))
    (move : Crossing.{0,0} k) (cmp : Bridge.Uniqueness.{0,0} k) :
    Nonempty (D.Cross E f g e) := by
  obtain ⟨L,_⟩ := D.geometric s (x.cubic p) p x e
  obtain ⟨R,_⟩ := E.geometric t (y.cubic q) q y e
  have pL : Plain (wt e T.g) (lift e T.g T.g 1 (D.actual f).m) :=
    ⟨L.vanishes,fun w i hi => ((D.actual f).grade.support e w i hi).1,L.squares⟩
  have pR : Plain (wt e S.g) (lift e S.g S.g 1 (E.actual g).m) :=
    ⟨R.vanishes,fun w i hi => ((E.actual g).grade.support e w i hi).1,R.squares⟩
  have moved := move.path z pL (present b e) (present c e)
  obtain ⟨u⟩ := moved.mp ⟨asTarget L.arrow⟩
  obtain ⟨a,gr,bj,eq⟩ := cmp pL pR
    (target_valid c e) u (asTarget R.arrow)
  exact ⟨Characteristic.Unfold.Route.ofArray a gr bj eq⟩

#print axioms cross_on_graphs
end HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular.Family
end

