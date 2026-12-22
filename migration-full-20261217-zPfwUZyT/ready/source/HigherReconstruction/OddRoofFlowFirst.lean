import HigherReconstruction.OddRoofFlowVisible
import HigherReconstruction.OddRoofFlowDG
import HigherReconstruction.HHAngularAxisSigns
/-! In the signed geometric normalization the entire one-vertex
angular correction, not just the diagonal on generators, is the
already compiled HKR row. -/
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


open HigherReconstruction.ContactFormal.HKR
open Graph
variable (P : Palette k I) {K : Type*} [Field K] (G : Edge.Geometry K k)
  (f : MvPowerSeries I k)

omit [CharZero k] in
theorem single_select (J : List (Summand P)) :
    select P 0 J = singles J := rfl

theorem single_read (w : List P.S) :
    correction (select P 0 (((G.family P).actual f).terms w.length)) w = CF.firstRow P f w := by
  rw [single_select,Angular.Family.actual,CF.firstRow]
  simp only [Star.network]
  by_cases e : 3 ≤ w.length
  · rw [dif_pos e,dif_pos e]
    have app (A B : List (Summand P)) : singles (A++B) = singles A ++ singles B :=
      List.filter_append A B
    rw [app,Star.only,Star.no_single,List.append_nil]
    rfl
  rw [dif_neg e,dif_neg e]
  rfl

theorem angular_first :
    angularRow P ((G.family P).actual f) 0 =
      Unfold.lift false P.g P.g 1 (CF.firstRow P f) := by
  rw [angularRow]
  exact congrArg (Unfold.lift false P.g P.g 1) (funext (single_read P G f))

variable {P f}
namespace Series
variable (T : Series P W) {a b : ℕ → LP k I} {x y : LP k I}
    {r s p : ℤ} {u v : Word k I}


omit [CharZero k] in
theorem first_eq (x : LP k I) : T.pointRow x 0 = T.first 1 x := by
  simp [pointRow,first]

def FirstRead (f : MvPowerSeries I k) : Prop :=
  T.first 1 (Weight.source f) = Unfold.lift false P.g P.g 1 (CF.firstRow P f)

theorem first_row (e : T.FirstRead f) :
    T.pointRow (Weight.source f) 0 = angularRow P ((G.family P).actual f) 0 := by
  rw [first_eq,angular_first]
  exact e

#print axioms single_read
#print axioms angular_first
#print axioms first_eq
#print axioms first_row
end Series
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
