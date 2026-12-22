import HigherReconstruction.HHBarCharSpliceTensor
import HigherReconstruction.HHBarCharSpliceWalkChain
import HigherReconstruction.HHBarCharGaugeAction

/-! The explicit value on any mixed path satisfies the Hochschild
equation in the specialized two-object dg category. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Splice
open Prism
variable {D : RawDG k g} {W : Prism.Odd D} {E : StrictUnit D} {t : k}
    (J : Gauge.Lift W E t)
set_option maxHeartbeats 850000

variable (z : D.bar.cycles p)

theorem read_false (w : Path k A) (h : Prism.Mono false w) :
    ev (readout J z) false w = symbol z (tensor w) := by
  rw [readout_ev,walk_false J w h,coeval,eval_cell,E.theta,E.theta,E.leftUnit,E.rightUnit]

theorem read_leading (w : Path k A) :
    coeval z (leading J w) = Prism.front D p (readout J z) w := by
  cases w with
  | nil => rw [leading,Prism.front,map_zero]
  | cons x w =>
    rcases x with ⟨a,j⟩
    rw [leading,Prism.front,readout_ev]
    exact (eval_compatible D (p+1) (symbol z) a _ (walk_long J j w)).1

theorem read_trailing (i : Bool) (w : Path k A) :
    koszulSign k (p+1) • coeval z (trailing J i w) = - Prism.back D (readout J z) i w := by
  cases w with
  | nil => rw [trailing,Prism.back,map_zero,smul_zero,neg_zero]
  | cons x w =>
    rw [trailing,Prism.back,readout_ev,map_neg,smul_neg,
      Gauge.eval_right z _ (parity_long (g:=g) (walk_long J i _)),gamma_eval z (walk_long J i _),
      map_smul,LinearMap.smul_apply]

theorem active_theta (W : Prism.Odd D) (p : ℤ) (i : Bool) :
    θ g p (W.active i) = koszulSign k p • W.active i := by
  cases i
  · simp [Odd.active]
  · change θ g p W.x = koszulSign k p • W.x
    rw [theta_grade p W.grade,zero_add,mul_one]

theorem read_flux (i : Bool) (w : Path k A) :
    koszulSign k (p+1) • coeval z (flux J i w) =
      W.shear i (stop i w) (ev (readout J z) i w) := by
  have h := (eval_compatible D (p+1) (symbol z) (W.active i) _ (walk_long J i w)).1
  change coeval z (left D _ _) = D.mul _ (coeval z _) at h
  have b := Gauge.eval_right z (W.active (stop i w)) (parity_long (g:=g) (walk_long J i w))
  rw [active_theta,sign_one,neg_one_smul,right_neg,map_neg,neg_eq_iff_eq_neg] at b
  rw [flux,map_add,smul_add,h,active_theta,map_smul,LinearMap.smul_apply,smul_smul,
    sign_square,one_smul,b,smul_neg,Odd.shear,readout_ev,gamma_eval z (walk_long J i w),
    map_smul,LinearMap.smul_apply,sub_eq_add_neg]

theorem read_face (i s : Bool) (w : Path k A) :
    coeval z (face J s i w) = inside W s i (ev (readout J z) i) w := by
  rw [test_face,show ev (readout J z) i = (fun u => coeval z (walk J i u)) from
    funext (readout_ev J z i)]

theorem scalar_cocycle (i : Bool) (w : Path k A) :
    D.d (ev (readout J z) i w) =
      koszulSign k (p+1) • inside W false i (ev (readout J z) i) w +
      koszulSign k (p+1) • Prism.front D p (readout J z) w - Prism.back D (readout J z) i w -
      t • shifted W p (readout J z) i w := by
  rw [readout_ev,coeval_closed z (walk_long J i w),walk_chain]
  simp only [map_add,map_smul,map_sub,smul_add,smul_sub]
  rw [read_face,read_leading,read_trailing,smul_comm (koszulSign k (p+1)) t,
    smul_comm (koszulSign k (p+1)) t,read_flux,read_face,shifted,smul_sub]
  abel

#print axioms scalar_cocycle
#print axioms read_false
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
