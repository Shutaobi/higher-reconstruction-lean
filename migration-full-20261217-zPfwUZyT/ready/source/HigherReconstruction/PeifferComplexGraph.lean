import HigherReconstruction.PeifferCountTerminal
import HigherReconstruction.PeifferCountComposite
import HigherReconstruction.PeifferCountOriginal
import HigherReconstruction.PeifferCountExternal
import HigherReconstruction.HHBarCFConnection
/-! # The actual angular charts realize every selected deep split column
No classification of all superalgebra operations and no chosen second
Smith model is needed: use the actual geometric model on each chart. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular.Family
open ContactDescent.Small ContactDescent.Small.Bridge
open FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
open DiagonalRect DiagonalExterior DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open Characteristic.Unfold
universe u v w z
variable {k : Type u} [Field k] [CharZero k] {I J : Type v}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A : Type w} {B : Type z} [Field A] [Field B]
  {T : Palette k I} {S : Palette k J}
  (D : Family A T) (E : Family B S)
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 6500

/-- The real input on a family is CF's scalar polynomial identity A4;
the operation used here is the all-arity graph sum, by definition. -/
abbrev graph (h : MvPowerSeries I k) (e : Bool) :=
  lift e T.g T.g 1 (D.actual h).m

abbrev GraphRoute (f : MvPowerSeries I k) (g : MvPowerSeries J k) (e : Bool) :=
  Route (wt e T.g) (wt e S.g) (D.graph f e) (E.graph g e)

theorem selected_plain {f : MvPowerSeries I k} {e : Bool}
    {b : I → MvPowerSeries I k} (L : KoszulModel.Minimal b e (wt e T.g) (D.graph f e)) :
    Plain (wt e T.g) (D.graph f e) :=
  ⟨L.vanishes, fun w i hi => ((D.actual f).grade.support e w i hi).1, L.squares⟩

theorem selected_route (s : D.A4) (t : E.A4)
    {f : MvPowerSeries I k} {g : MvPowerSeries J k}
    {b : I → MvPowerSeries I k} {c : J → MvPowerSeries J k} {e : Bool}
    (p : Reduced f g e b c) (cmp : Bridge.Uniqueness.{u,max u v} k) :
    Nonempty (D.GraphRoute E f g e) := by
  obtain ⟨L,_⟩ := D.geometric s (p.left_deep.cubic p.left) p.left p.left_deep e
  obtain ⟨M,_⟩ := E.geometric t (p.right_deep.cubic p.right) p.right p.right_deep e
  exact composite p.common (cmp.at_target b e) (cmp.at_target c e)
    (D.selected_plain L) (E.selected_plain M) L.arrow M.arrow

/-- Reading the canonical Spec does not choose a new comparison map.
Only its two documented operation equalities are rewritten. -/
def as_spec_route {f : MvPowerSeries I k} {g : MvPowerSeries J k} {e : Bool}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (p : D.GraphRoute E f g e) : (D.spec f hf).Keller (E.spec g hg) e where
  e := p.e
  coal := p.coal
  unit := p.unit
  grade := p.grade
  chain := by
    rw [D.rolled _ _ e, E.rolled _ _ e]
    exact p.chain

theorem as_spec_route_map {f : MvPowerSeries I k} {g : MvPowerSeries J k} {e : Bool}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (p : D.GraphRoute E f g e) :
    (D.as_spec_route E hf hg p).e = p.e := rfl

theorem selected_keller (s : D.A4) (t : E.A4)
    {f : MvPowerSeries I k} {g : MvPowerSeries J k}
    {b : I → MvPowerSeries I k} {c : J → MvPowerSeries J k} {e : Bool}
    (p : Reduced f g e b c) (cmp : Bridge.Uniqueness.{u,max u v} k) :
    Nonempty ((D.spec f (p.left_deep.cubic p.left)).Keller
      (E.spec g (p.right_deep.cubic p.right)) e) :=
  (D.selected_route E s t p cmp).map (D.as_spec_route E _ _)

#print axioms selected_plain
#print axioms as_spec_route_map
#print axioms selected_route
#print axioms selected_keller
end HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular.Family

