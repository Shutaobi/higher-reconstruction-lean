import HigherReconstruction.HHBarCharGaugeCoevaluation

/-! The two-sided bar, twisted at its output, augmented to the
twisted rank-one right module.  A coevaluation yields an honest
degree-zero right-linear chain section of this augmentation. -/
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

def twisted (W : Prism.Odd D) (t : k) (a : L k A) : L k A :=
  D.d a + t • D.mul W.x a

def twistedBar (W : Prism.Odd D) (t : k) (v : V k A) : V k A :=
  bd D v + t • left D W.x v

namespace Lift
variable (J : Lift W E t)

def sectionMap : L k A →ₗ[k] V k A where
  toFun a := right D (θ g 1 a) J.v
  map_add' a c := by rw [map_add,right_add]
  map_smul' r a := by rw [map_smul,right_smul]; rfl

theorem apply (a : L k A) : J.sectionMap a = right D (θ g 1 a) J.v := rfl

theorem unit_image : J.sectionMap E.e = J.v := by
  rw [apply,E.theta,E.right_unit J.grade.1]

theorem right_linear (a c : L k A) :
    J.sectionMap (D.mul a c) = right D (θ g 1 c) (J.sectionMap a) := by
  rw [apply,apply,theta_mul,right_comp]

theorem section_grade {a : L k A} (h : Grade g (p-1) a) : J.sectionMap a ∈ piece k g p :=
  last_grade D (theta_preserves 1 h) J.grade (zero_add p)

theorem split (a : L k A) : aug D (J.sectionMap a) = a := by
  rw [apply,(aug_compatible D a _ J.grade.1).2,J.unit,E.leftUnit]

theorem chain_map (a : L k A) : twistedBar W t (J.sectionMap a) = J.sectionMap (twisted W t a) := by
  have hW : θ g 1 W.x = -W.x := by
    rw [theta_grade 1 W.grade,show koszulSign k (1*(0+1)) = -1 by rfl,neg_one_smul]
  rw [twistedBar,twisted,map_add,map_smul,apply,apply,apply,
    right_rule D _ J.grade,show koszulSign k 0 = 1 by rfl,one_smul,J.chain,map_smul,map_add,
    left_right,right_comp,theta_mul,hW,map_neg,LinearMap.neg_apply,right_neg,neg_smul,
    smul_add,smul_neg]
  abel

theorem coeval_section (z : D.bar.cycles p) (a : L k A) :
    coeval z (J.sectionMap a) = D.mul (coeval z J.v) a :=
  (eval_compatible D (p+1) (symbol z) a _ J.grade.1).2

#print axioms chain_map
#print axioms split
#print axioms coeval_section
end Lift
end Gauge
end HigherReconstruction.Characteristic.DiagonalBar
