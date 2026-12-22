import HigherReconstruction.HHBarCharGaugeSection
/-! Appending the unit contracts the augmentation after twisting
the *left* end.  This contraction is k-linear, not right-linear. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Gauge
variable {D : RawDG k g} {x y : L k A} {s : ℤ}
set_option maxHeartbeats 800000

variable {W : Prism.Odd D} {E : StrictUnit D} {t : k}

variable (E : StrictUnit D)

def rear (v : V k A) := -(parity g v * letter E.e)
def tailUnit (a : L k A) := letter a * letter E.e

theorem rear_grade {v : V k A} (h : v ∈ piece k g p) : rear E v ∈ piece k g (p-1) := by
  rw [rear,gamma_piece h,smul_mul_assoc]
  refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ⟨?_,?_⟩)
  · exact atLeast_mono (atLeast_mul h.1 (atLeast_letter _)) (by decide)
  · rw [show p-1-2=p-2+(-1) by omega]
    exact grade_mul h.2 (letter_grade E.grade)

theorem rear_contract {v : V k A} (h : v ∈ piece k g p) :
    bd D (rear E v) + rear E (bd D v) = v - tailUnit E (aug D v) := by
  have l : D.project (parity g v * letter E.e) = 0 := by
    rw [gamma_piece h,smul_mul_assoc,map_smul,D.project_long (atLeast_mul h.1 (atLeast_letter _)),
      smul_zero]
  have f (a : L k A) : parity g (letter a) = -letter (θ g 1 a) := by
    simpa only [one_mul,parity_one] using parity_last g a (1 : V k A)
  rw [rear,map_neg,bd_apply,l,map_zero,zero_sub,neg_neg,b_last,parity_b,parity_flip,
    E.closed,map_zero,mul_zero,sub_zero,E.right_unit h.1,rear,bd_apply,map_sub,f,sub_mul,
    tailUnit,aug,LinearMap.neg_apply,LinearMap.comp_apply,map_neg,neg_mul,neg_mul]
  abel

theorem empty_zero {v : V k A} (h : v ∈ AtLeast k A 2) : counit k A v = 0 := by
  apply on_cells (P:=fun z => counit k A z = 0) v h
  · exact map_zero _
  · intro u v a b; rw [map_add,a,b,zero_add]
  · intro r u a; rw [map_smul,a,smul_zero]
  · intro a w b; rw [map_mul,counit_letter,mul_zero]

theorem skew_rear (W : Prism.Odd D) {v : V k A} (h : v ∈ piece k g p) :
    left D W.x (rear E v) + rear E (left D W.x v) = 0 := by
  have hl := first_grade D (p:=1) W.grade h rfl
  rw [rear,rear,gamma_piece h,gamma_piece hl,koszulSign_add,sign_one,neg_one_mul,
    smul_mul_assoc,smul_mul_assoc,map_neg,map_smul,left_last,empty_zero h.1,
    zero_smul,add_zero,neg_smul]
  abel

theorem twist_contract (W : Prism.Odd D) (t : k) {v : V k A} (h : v ∈ piece k g p) :
    twistedBar W t (rear E v) + rear E (twistedBar W t v) =
      v - tailUnit E (aug D v) := by
  have f (a b : V k A) : rear E (a + t • b) = rear E a + t • rear E b := by
    rw [rear,rear,rear,map_add,map_smul,add_mul,smul_mul_assoc,neg_add,smul_neg]
  rw [twistedBar,twistedBar,f,add_add_add_comm,rear_contract E h,←smul_add,skew_rear E W h,
    smul_zero,add_zero]

#print axioms twist_contract
#print axioms rear_grade
end Gauge
end HigherReconstruction.Characteristic.DiagonalBar
