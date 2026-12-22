import HigherReconstruction.PeifferCountSpec
import HigherReconstruction.PeifferCountExternal
import HigherReconstruction.HHBarKoszulSmith
/-! # Generic Keller and actual Smith eq. 4 produce the required unmarked bar comparison -/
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


theorem keller_smith_reduced (p : Reduced X.h Y.h e b c)
    (q : Uniqueness.{u,max u w} k)
    (x : X.Square) (y : Y.Square) (a : X.Classify) (a' : Y.Classify)
    (f : KoszulModel.SmithMap b X.S.g X.r) (g : KoszulModel.SmithMap c Y.S.g Y.r) :
    Nonempty (X.Keller Y e) :=
  X.keller_of_reduced Y p (q.at_target b e) (q.at_target c e)
    x y a a' f.point g.point

#print axioms keller_smith_reduced

end Characteristic.K.HExt.Unary.Monomial.Graph.Angular.Spec
end HigherReconstruction

