import HigherReconstruction.DiagonalAngularStarAnalytic
import HigherReconstruction.DiagonalAngularStarTests
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

variable {P : Palette k I}

/-- A schedule whose one-vertex row is the preceding stable list,
and whose multi-vertex rows are untouched. -/
def withRows (S : Schedule P) : Schedule P where
  rows {b} := match b with
    | 0 => fun js m => rows P o js m
    | _+1 => fun js m => S.rows js m
  stable := by
    intro b js js' hs he m
    cases b with
    | zero => exact stable P o js js' hs he m
    | succ b => exact S.stable js js' hs he m

variable [LinearOrder K] (S : Schedule P) (μ : Volumes K k)

theorem withRows_singleton (h : ∀ m, Normalized (μ 0 m)) (j : Weight.Key I) :
    (withRows o S).row o μ [j] = Cut.singleton P o j := by
  funext w
  change P.basic.repr (mixed o ([j].get : Fin 1 → Weight.Key I)
    w.get (μ 0 w.length) (rows P o [j].get w.length)) = _
  rw [first_read P o _ _ _ (h w.length),List.ofFn_get]
  rfl

theorem withRows_higher (js : List (Weight.Key I)) (h : 2 ≤ js.length) :
    (withRows o S).row o μ js = S.row o μ js := by
  match js with
  | [] => simp at h
  | [_] => simp at h
  | _::_::_ => rfl

theorem withRows_table (h : ∀ m, Normalized (μ 0 m)) (js : List (Weight.Key I)) :
    (withRows o S).row o μ js =
      match js with
      | [] => 0
      | [j] => Cut.singleton P o j
      | _::_::_ => S.row o μ js := by
  match js with
  | [] => rfl
  | [j] => exact withRows_singleton o S μ h j
  | _::_::_ => rfl

namespace Analytic
variable (A : Analytic K k)

theorem first_schedule (j : Weight.Key I) :
    (withRows o S).row o A.volumes [j] = Cut.singleton P o j :=
  withRows_singleton o S A.volumes A.normalized j

theorem empty_schedule (r : ℤ) (w : Fin 0 → E P) :
    P.basic.repr.symm ((withRows o S).row o A.volumes [⟨∅,r,0⟩] (List.ofFn w)) =
      period k r • (1 : Exterior k I) := by
  rw [first_schedule,singleton_empty]

theorem euler_schedule (r : ℤ) (w : Fin 1 → E P) :
    P.basic.repr.symm ((withRows o S).row o A.volumes [⟨{none},r,0⟩] (List.ofFn w)) =
      ((w 0).2:k) • period k r • P.basic (w 0) := by
  rw [first_schedule,singleton_euler]

#print axioms withRows
#print axioms withRows_singleton
#print axioms withRows_higher
#print axioms withRows_table
#print axioms first_schedule
#print axioms empty_schedule
#print axioms euler_schedule
end Analytic

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

