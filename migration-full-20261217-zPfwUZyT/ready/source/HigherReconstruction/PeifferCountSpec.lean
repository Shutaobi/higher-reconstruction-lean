import HigherReconstruction.PeifferCountComposite
import HigherReconstruction.PeifferCountReduction
import HigherReconstruction.HHBarAngularRoute
/-!
# The descended common-source data supply the unmarked §3.1 comparison
Both Smith models are required to map to the actual Koszul targets, not
to dg algebras abstractly identified with them. All data refer to the
equations X.h and Y.h and the very same b and c as in Reduced.
-/
noncomputable section
namespace HigherReconstruction
open ContactDescent.Small ContactDescent.Small.Bridge
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect
open scoped Classical
universe u v w z
variable {k : Type u} [Field k] {B : Type w}
set_option maxHeartbeats 850000
set_option maxRecDepth 3300
open FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalScalar
open DiagonalTower DiagonalClasses DiagonalEnriched
open Characteristic.K Characteristic.K.Axis.Residual
open Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
open Characteristic.Unfold
variable {I : Type w} [Fintype I] [DecidableEq I] {b : I → P k I} {e : Bool}
set_option synthInstance.maxHeartbeats 200000

namespace Characteristic.K.HExt.Unary.Monomial.Graph.Angular.Spec
variable [CharZero k] {K : Type v} {K' : Type z} [Field K] [Field K']
    [Fintype B] [DecidableEq B] {c : B → P k B}
    (X : Spec k I K) (Y : Spec k B K')


theorem unfolded_plain (x : X.Square) (a : X.Classify) (e : Bool) :
    Plain (Unfold.wt e X.S.g) (X.rolled e) := by
  let N := X.point x a
  change Plain (Unfold.wt e N.tgt.g) (N.model e)
  constructor
  · intro i
    simp [Node.model,Unfold.lift,N.rmin.zero]
  · exact fun w i hi => (N.rg.support e w i hi).1
  · exact (N.squares e).2

abbrev LocalPoint (b : I → P k I) :=
  KoszulModel.Point b X.S.g (Smith.adjust X.S.g X.r)

theorem keller_of_reduced (p : Reduced X.h Y.h e b c)
    (d : Comparison.{u,w,max u w} b e) (d' : Comparison.{u,w,max u w} c e)
    (x : X.Square) (y : Y.Square) (a : X.Classify) (a' : Y.Classify)
    (f : X.LocalPoint b) (g : Y.LocalPoint c) :
    Nonempty (X.Keller Y e) :=
  composite p.common d d' (X.unfolded_plain x a e) (Y.unfolded_plain y a' e)
    (f.unfold (X.point x a).rg e) (g.unfold (Y.point y a').rg e)

#print axioms unfolded_plain
#print axioms keller_of_reduced

end Characteristic.K.HExt.Unary.Monomial.Graph.Angular.Spec
end HigherReconstruction

