import HigherReconstruction.DiagonalSection31ExistingResidualModelRoute31
import HigherReconstruction.PeifferComplexGraph

/-! Apply the existing-source transport to the very two selected
all-arity graph models. Their minimal maps are the original
geometric arrows to the two actual HExt algebras. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular.Family
open ContactDescent.Small ContactDescent.Small.Bridge
open FormalDiagonalHessian Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open PointRecovery.Morita (Zigzag)
universe z w

variable {k I J : Type} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Type z} {B : Type w} [Field A] [Field B]
  {T : Palette k I} {S : Palette k J} (D : Family A T) (E : Family B S)

theorem selected_route_of_residual_zigzag31 (s : D.A4) (t : E.A4)
    {f : MvPowerSeries I k} {g : MvPowerSeries J k}
    {b : I → MvPowerSeries I k} {c : J → MvPowerSeries J k} {e : Bool}
    (sp : HigherReconstruction.DiagonalMixed.Splits f b) (db : Deep b) (sq : HigherReconstruction.DiagonalMixed.Splits g c) (dc : Deep c)
    (z : Zigzag (HExt.model b e) (HExt.model c e))
    (crossing : Bridge.Crossing.{0,0} k) (cmp : Bridge.Uniqueness.{0,0} k) :
    Nonempty (D.GraphRoute E f g e) := by
  obtain ⟨L,_⟩ := D.geometric s (db.cubic sp) sp db e
  obtain ⟨M,_⟩ := E.geometric t (dc.cubic sq) sq dc e
  exact route_of_existing_residual_models31 crossing cmp z
    (D.selected_plain L) (E.selected_plain M) L.arrow M.arrow

#print axioms selected_route_of_residual_zigzag31
end HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular.Family
end
