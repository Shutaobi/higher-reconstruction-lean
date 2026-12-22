import HigherReconstruction.PeifferCountLift
import HigherReconstruction.PeifferCountDetection
/-! # Decoding the source differential and the target unary term -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect
open scoped Classical
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w}
set_option maxHeartbeats 850000
set_option maxRecDepth 3300
open FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalScalar
open DiagonalTower DiagonalClasses DiagonalEnriched
open Characteristic.K Characteristic.K.Axis.Residual
open Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
open Characteristic.Unfold
variable {I : Type w} [Fintype I] [DecidableEq I] {b : I → P k I} {e : Bool}
  {m : Ops k A} {g₀ : A → ℤ} {F : Rows k I A}
set_option synthInstance.maxHeartbeats 200000

variable (t : Taylor b e g₀ m F)
theorem on_letter (w : List A) :
    taylor (terms t) (word w) = terms t w := by
  rw [taylor_word]
  cases w
  · exact (terms_empty t).symm
  · rfl

theorem on_weight {n : ℤ} {x : Words k A} (hx : x ∈ BarTriangular.Homogeneous k g₀ n) :
    decode b e (n+1) (taylor (terms t) x) = weigh F x := by
  refine by_degree ((decode b e (n+1)).comp (taylor (terms t))) (weigh F) hx ?_
  intro w h
  rw [LinearMap.comp_apply,on_letter,← h,weigh_word,terms_dec]

theorem applied (hm : Minimal g₀ m) (w : List A) :
    decode b e (degree g₀ w+1+1) (taylor (terms t) (insertionBar g₀ m (word w))) =
    Square.diff b (F w) + quadratic g₀ F w :=
  (on_weight t (inserted hm w)).trans (t.chain w)

theorem one_piece (w : List A) :
    decode b e (degree g₀ w+1+1) (unary (operations b e) (terms t w)) =
      Square.diff b (F w) := by
  rw [terms,← encode_d,decode_encode]
  exact (into_diff b (e:=e) (n:=degree g₀ w+1) (into_onto b _ (t.grade w)).choose).trans
    (congrArg (Square.diff b) (into_onto b _ (t.grade w)).choose_spec)

theorem membership_right (w : List A) :
    taylor (operations b e) (expand (terms t) (word w)) ∈
      target k I e (degree g₀ w+1+1) := by
  unfold target
  rw [add_sub_cancel_right]
  exact right_mem ((raw_grade b).form e) (terms_grade t) w

theorem membership_left (hm : Minimal g₀ m) (w : List A) :
    taylor (terms t) (insertionBar g₀ m (word w)) ∈ target k I e (degree g₀ w+1+1) := by
  unfold target
  rw [add_sub_cancel_right]
  exact left_mem hm (terms_grade t) w

#print axioms applied
#print axioms one_piece
#print axioms membership_right

end HigherReconstruction.ContactDescent.Small.Bridge

