import HigherReconstruction.OddRoofPaths

/-! Exact cuts of the shifted path prism. The trailing term is defined
recursively, so no Fubini or convergence assumption appears. Its two
projections recover the head and the end state respectively. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open scoped TensorProduct
variable (P : Palette k I)

theorem U_nil (i : Bool) (v : W P) : counit k _ (U P i v) = 0 := by
  induction v using word_ind with
  | zero => simp
  | add x y h j => rw [map_add,map_add,h,j,add_zero]
  | smul r w h => rw [map_smul,map_smul,h,smul_zero]
  | basis w =>
    cases w with
    | nil => rw [word_nil,U_one,counit_letter]
    | cons a w =>
      rw [U_cons,map_add,map_mul,map_mul,counit_letter,counit_letter,zero_mul,zero_mul,add_zero]

theorem core_U (i : Bool) (v : W P) :
    corestrict (U P i v) = counit k _ v • q P i := by
  induction v using word_ind with
  | zero => simp
  | add x y h j => rw [map_add,map_add,h,j,map_add,add_smul]
  | smul r w h => rw [map_smul,map_smul,h,map_smul,smul_eq_mul,mul_smul]
  | basis w =>
    cases w with
    | nil => rw [word_nil,U_one,cogenerator,map_one (counit k _),one_smul]
    | cons a w => rw [U_cons,map_add,core_first,core_first,U_nil,zero_smul,add_zero]

theorem U_empty (i : Bool) : corestrict.comp (U P i) = Twist.empty (q P i) := by
  apply LinearMap.ext
  intro v
  exact core_U P i v

def trail : Bool → List (E P) → Biwords k (E P)
  | i,[] => (1 : W P) ⊗ₜ[k] (letter (q P i))
  | i,a::w => (1 : W P) ⊗ₜ[k] (U P i (word (a::w))) +
      front (letter (Y P i (first i a) (atom P a))) (trail (first i a) w)

theorem pass (i : Bool) (a : E P) (t : Biwords k (E P)) :
    TensorProduct.map (U P i) LinearMap.id (front (basis P a) t) =
      front (letter (q P i)) (front (basis P a) t) +
      front (letter (Y P i (first i a) (atom P a)))
        (TensorProduct.map (U P (first i a)) LinearMap.id t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y h j => simp only [map_add,h,j]; abel
  | tmul x y =>
    simp only [front,TensorProduct.map_tmul,LinearMap.id_apply,LinearMap.mul_apply',
      U_cons_linear,TensorProduct.add_tmul]

theorem deconcat_U (i : Bool) (w : List (E P)) :
    deconcat (U P i (word w)) =
      TensorProduct.map (U P i) LinearMap.id (deconcat (word w)) + trail P i w := by
  induction w generalizing i with
  | nil =>
    rw [word_nil,U_one,deconcat_letter,deconcat_one,TensorProduct.map_tmul,LinearMap.id_apply,
      U_one,trail,add_comm]
  | cons a w ih =>
    have eq : deconcat (word (k:=k) (a::w)) =
        (1 : W P) ⊗ₜ[k] word (a::w) + front (basis P a) (deconcat (word w)) := by
      rw [basis_cons,basis,deconcat_letter_mul]
    rw [trail,U_cons,map_add,deconcat_letter_mul,deconcat_letter_mul,ih,eq,map_add,map_add,
      map_add,pass]
    simp only [front,TensorProduct.map_tmul,LinearMap.id_apply,U_one,LinearMap.mul_apply',
      mul_one,TensorProduct.tmul_add]
    abel

theorem trail_empty (i : Bool) (w : List (E P)) (a : A P) :
    TensorProduct.map (Twist.empty a) LinearMap.id (trail P i w) = a ⊗ₜ[k] U P i (word w) := by
  cases w with
  | nil =>
    rw [trail,TensorProduct.map_tmul,Twist.empty_apply,map_one (counit k _),one_smul,
      word_nil,U_one,LinearMap.id_apply]
  | cons b w =>
    have h (y : A P) :
        (Twist.empty a).comp (LinearMap.mul k (W P) (letter y)) = 0 := by
      apply LinearMap.ext
      intro z
      rw [LinearMap.comp_apply,LinearMap.mul_apply',Twist.empty_apply,map_mul,counit_letter,
        zero_mul,zero_smul,LinearMap.zero_apply]
    rw [trail,map_add,TensorProduct.map_tmul,Twist.empty_apply,map_one (counit k _),one_smul,
      LinearMap.id_apply,front,← LinearMap.comp_apply (TensorProduct.map _ _) (TensorProduct.map _ _),
      ← TensorProduct.map_comp,h,TensorProduct.map_zero_left,LinearMap.zero_apply,add_zero]

theorem trail_left (i : Bool) (a : E P) (w : List (E P)) :
    TensorProduct.map corestrict LinearMap.id (trail P i (a::w)) =
      Y P i (first i a) (atom P a) ⊗ₜ[k] U P (first i a) (word w) := by
  have h (x : A P) : corestrict.comp (LinearMap.mul k (W P) (letter x)) = Twist.empty x := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.comp_apply,LinearMap.mul_apply',core_first,Twist.empty_apply]
  rw [trail,map_add,TensorProduct.map_tmul,core_one,TensorProduct.zero_tmul,zero_add,front,
    ← LinearMap.comp_apply (TensorProduct.map _ _) (TensorProduct.map _ _),← TensorProduct.map_comp,
    h,LinearMap.comp_id,trail_empty]

theorem trail_right (i : Bool) (w : List (E P)) :
    TensorProduct.map LinearMap.id corestrict (trail P i w) =
      framed P i w ⊗ₜ[k] q P (lastState i w) := by
  induction w generalizing i with
  | nil => rw [trail,TensorProduct.map_tmul,cogenerator,LinearMap.id_apply,framed,lastState]
  | cons a w ih =>
    have h (x : A P) : (TensorProduct.map LinearMap.id corestrict).comp
        (front (letter x)) =
        (TensorProduct.map (LinearMap.mul k (W P) (letter x)) LinearMap.id).comp
          (TensorProduct.map LinearMap.id (corestrict (k:=k) (A:=E P))) := by
      rw [front,← TensorProduct.map_comp,← TensorProduct.map_comp,LinearMap.id_comp,
        LinearMap.comp_id,LinearMap.id_comp,LinearMap.comp_id]
    rw [trail,map_add,TensorProduct.map_tmul,core_U,counit_word,zero_smul,TensorProduct.tmul_zero,
      zero_add,← LinearMap.comp_apply (TensorProduct.map _ _) (front _),h,
      LinearMap.comp_apply,ih,TensorProduct.map_tmul,LinearMap.id_apply,LinearMap.mul_apply',
      lastState,framed]

#print axioms core_U
#print axioms deconcat_U
#print axioms trail_left
#print axioms trail_right
end Prism
end Taylor
end HigherReconstruction.OddRoof
