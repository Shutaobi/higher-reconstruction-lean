import HigherReconstruction.HHBarCharBiCocycle
import HigherReconstruction.HHBarCharBiRead

/-!
The entire Hochschild cocycle, arbitrary arities, gives a closed
two-ended graded map. This is the actual bar-to-diagonal chain formula.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


variable {D : RawDG k g} (z : D.bar.cycles p)

def coeval : Co k A := evaluate D (p+1) (symbol z)

theorem eval_tail (a b : L k A) (w : V k A) :
    evaluate D (p+1) (symbol z) (letter a * right D b (parity g w)) =
     -(koszulSign k (p+1) • D.mul (θ g (p+1) a)
        (D.mul (conv D ((θ g 1).comp (symbol z)) corestrict w) (θ g 1 b))) := by
  induction w using by_last with
  | zero => simp
  | add u v h j => simp only [map_add,mul_add,h,j,LinearMap.add_apply,smul_add,neg_add]
  | smul r i h =>
    simp only [map_smul,mul_smul_comm,h,LinearMap.smul_apply,smul_neg]
    rw [smul_comm]
  | empty => rw [parity_one,right_one,mul_zero,map_zero,conv_one,core_one];simp
  | snoc w c =>
    rw [parity_last,map_neg,right_apply,mul_neg,map_neg,← mul_assoc,eval_cell,conv_last,
      LinearMap.comp_apply,symbol_sign,theta_mul,theta_twice]
    simp only [map_smul,LinearMap.smul_apply,D.assoc,smul_smul,sign_square,one_smul]

theorem theta_odd (a : L k A) : D.d (θ g 1 a) = -θ g 1 (D.d a) := by
  rw [theta_d,sign_one,neg_one_smul,neg_neg]

theorem theta_comm (g : A → ℤ) (p : ℤ) (a : L k A) :
    θ g 1 (θ g p a) = θ g p (θ g 1 a) := by
  rw [← theta_add,← theta_add,add_comm]

theorem closed_cell (a b : L k A) (w : V k A) :
    D.d (coeval z (letter a * w * letter b)) =
      koszulSign k (p+1) • coeval z (bd D (letter a * w * letter b)) := by
  unfold coeval
  rw [eval_cell,leibniz,leibniz,theta_odd,theta_comm,symbol_sign,two_faces,
    bd_cell]
  simp only [map_add,map_sub,eval_cell,eval_head,eval_tail,theta_d]
  simp only [map_smul,map_add,map_sub,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.sub_apply,map_neg,smul_sub,smul_add,smul_neg,smul_smul,sign_square,one_smul,sign_one,neg_one_mul,mul_neg_one]
  abel

theorem coeval_closed {v : V k A} (h : v ∈ AtLeast k A 2) :
    D.d (coeval z v) = koszulSign k (p+1) • coeval z (bd D v) := by
  apply on_cells (P:=fun w => D.d (coeval z w) =
      koszulSign k (p+1) • coeval z (bd D w)) v h
  · simp
  · intro u v h j; simp only [map_add,h,j,smul_add]
  · intro r v h; rw [map_smul,map_smul,h,map_smul,map_smul,smul_comm]
  · intro a w b; exact closed_cell z a b w

theorem coeval_grade {v : V k A} (hv : v ∈ piece k g q) :
    Grade g (p+1+q-1) (coeval z v) := by
  refine eval_grade D (p+1) (symbol z) ?_ hv
  intro n w hw
  rw [show n+(p+1)-1=n+p by omega]
  exact symbol_grade z hw

theorem coeval_on_unit (E : StrictUnit D) :
    coeval z (E.sectionMap E.e) = symbol z 1 := by
  rw [coeval,E.section_apply,← mul_one (letter E.e),eval_cell,E.theta,E.theta,
    E.theta,E.leftUnit,E.rightUnit]

#print axioms coeval_closed
#print axioms coeval_grade
#print axioms coeval_on_unit
end HigherReconstruction.Characteristic.DiagonalBar
