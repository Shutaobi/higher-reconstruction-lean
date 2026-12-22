import HigherReconstruction.PeifferCountDecode
import HigherReconstruction.HHBarKoszulProduct
/-! # Signed binary output and full bar intertwining after changing coefficient fields -/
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

theorem binary {p q n : ℤ} (a : p+q=n) (x : (model b e).c.X p) (y : (model b e).c.X q) :
    decode b e n (bil (operations b e) (encode b e p x) (encode b e q y)) =
      koszulSign k (p-1) • Square.product (into b e p x) (into b e q y) := by
  have h : encode b e n (koszulSign k (p-1) • (model b e).m a x y) =
      bil (operations b e) (encode b e p x) (encode b e q y) := mul_symm b e a x y
  rw [← h,decode_encode,map_smul]
  exact congrArg (fun z => koszulSign k (p-1) • z) (into_mul b (e:=e) a x y)

theorem on_split {l r w : List A} (a : l++r=w) :
    decode b e (degree g₀ w+1+1) (bil (operations b e) (terms t l) (terms t r)) =
      koszulSign k (degree g₀ l) • Square.product (F l) (F r) := by
  have s : degree g₀ l + 1 + (degree g₀ r + 1) = degree g₀ w + 1 + 1 := by
    rw [← a,degree_append];omega
  rw [terms,terms,binary s,add_sub_cancel_right,(into_onto b _ (t.grade l)).choose_spec,
    (into_onto b _ (t.grade r)).choose_spec]

theorem right (w : List A) :
    decode b e (degree g₀ w+1+1) (taylor (operations b e) (expand (terms t) (word w))) =
      Square.diff b (F w) + quadratic g₀ F w := by
  rw [at_word _ (no_higher b e) _ (terms_empty t),map_add,one_piece,map_list_sum,
    List.map_map,quadratic]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,r⟩ h
  exact on_split t (mem_splits.mp h)

theorem intertwine (hm : Minimal g₀ m) :
    (expand (terms t)).comp (insertionBar g₀ m) =
      (insertionBar (graded k I e) (operations b e)).comp (expand (terms t)) := by
  apply detect (terms_grade t)
  intro w
  apply decode_inj b e (degree g₀ w+1+1) (membership_left t hm w) (membership_right t w)
  exact (applied t hm w).trans (right t w).symm

#print axioms on_split
#print axioms intertwine

end HigherReconstruction.ContactDescent.Small.Bridge

