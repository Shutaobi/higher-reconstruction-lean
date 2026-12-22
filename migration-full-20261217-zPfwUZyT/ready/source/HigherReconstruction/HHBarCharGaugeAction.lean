import HigherReconstruction.HHBarCharGaugeAugmented

/-! The characteristic action is the roof from the twisted bar.
Precomposition with the section realizes this roof by a literal
closed graded endomorphism of the twisted right module. -/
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

variable (W : Prism.Odd D) (t : k) (z : D.bar.cycles p)

theorem twisted_eval {v : V k A} (hv : v ∈ AtLeast k A 2) :
    twisted W t (coeval z v) = koszulSign k (p+1) • coeval z (twistedBar W t v) := by
  have h := (eval_compatible D (p+1) (symbol z) W.x _ hv).1
  change coeval z (left D W.x v) = D.mul (θ g (p+1) W.x) (coeval z v) at h
  rw [twisted,coeval_closed z hv,twistedBar,map_add,map_smul,h,theta_grade _ W.grade,
    zero_add,mul_one,map_smul,LinearMap.smul_apply,smul_add,
    smul_comm (koszulSign k (p+1)) t,smul_smul (koszulSign k (p+1)),sign_square,one_smul]

theorem eval_right (a : L k A) {v : V k A} (hv : v ∈ AtLeast k A 2) :
    coeval z (right D (θ g 1 a) v) = D.mul (coeval z v) a :=
  (eval_compatible D (p+1) (symbol z) a _ hv).2

namespace Lift
variable {W t} (J : Lift W E t)

def action (J : Lift W E t) (z : D.bar.cycles p) : Module.End k (L k A) :=
  (coeval z).comp J.sectionMap

theorem action_mul (a : L k A) : J.action z a = D.mul (coeval z J.v) a :=
  J.coeval_section z a

theorem action_right (a b : L k A) :
    J.action z (D.mul a b) = D.mul (J.action z a) b := by
  rw [action_mul,action_mul,D.assoc]

theorem action_grade {a : L k A} (ha : Grade g (q-1) a) :
    Grade g (p+1+q-1) (J.action z a) :=
  coeval_grade z (J.section_grade ha)

theorem action_chain (a : L k A) :
    twisted W t (J.action z a) = koszulSign k (p+1) • J.action z (twisted W t a) := by
  have h : J.sectionMap a ∈ AtLeast k A 2 := by
    induction a using letter_ind with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b h j => rw [map_add]; exact Submodule.add_mem _ h j
    | smul r a h => rw [map_smul]; exact Submodule.smul_mem _ _ h
    | basis i =>
      have hi : Grade g (g i+1-1) (letter₀ k i) := by
        rw [add_sub_cancel_right]; exact atom_grade g i
      exact (J.section_grade hi).1
  rw [action,LinearMap.comp_apply,LinearMap.comp_apply,twisted_eval W t z h,J.chain_map]

theorem action_unit : J.action z E.e = coeval z J.v := by
  rw [action_mul,E.rightUnit]

end Lift
#print axioms twisted_eval
#print axioms Lift.action_chain
#print axioms Lift.action_grade
#print axioms Lift.action_right
end Gauge
end HigherReconstruction.Characteristic.DiagonalBar
