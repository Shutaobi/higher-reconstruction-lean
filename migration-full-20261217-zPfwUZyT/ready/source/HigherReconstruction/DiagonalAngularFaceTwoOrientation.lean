import HigherReconstruction.DiagonalAngularFaceTwoDomain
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

namespace TwoAerial.Polar

/- q=(e a,1+e c), (a,c) on the unit circle. In ordered columns
(de,dθ), the tangent is (a de-e c dθ, c de+e a dθ).
Outside grounds are held in their original order and add identity. -/
def jac (e a c : K) : Matrix (Fin 2) (Fin 2) K :=
  !![a,-(e*c); c,e*a]

def unjac (e a c : K) : Matrix (Fin 2) (Fin 2) K :=
  !![a,c; -(c/e),a/e]

theorem det_jac (e a c : K) (h : radius (a,c) = 1) :
    (jac e a c).det = e := by
  rw [Matrix.det_fin_two]
  change a*(e*a)-(-(e*c))*c = e
  calc
    _ = e * radius (a,c) := by unfold radius; ring
    _ = e := by rw [h,mul_one]

theorem det_unjac (e a c : K) (h : radius (a,c) = 1) :
    (unjac e a c).det = e⁻¹ := by
  rw [Matrix.det_fin_two]
  change a*(a/e)-c*(-(c/e)) = e⁻¹
  calc
    _ = radius (a,c) * e⁻¹ := by simp only [radius,div_eq_mul_inv]; ring
    _ = e⁻¹ := by rw [h,one_mul]

theorem inverse {e : K} (he : e ≠ 0) (a c : K) (h : radius (a,c) = 1) :
    unjac e a c * jac e a c = 1 := by
  have hh : a*a+c*c = 1 := h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jac,unjac,Matrix.mul_apply,Fin.sum_univ_two,div_eq_mul_inv]
  · exact hh
  · ring
  · ring
  · have e' : e⁻¹ * e = 1 := inv_mul_cancel₀ he
    calc
      _ = (a*a+c*c)*(e⁻¹*e) := by ring
      _ = 1 := by rw [hh,e',one_mul]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem grouped_orientation {e : K} (he : 0 < e) (a c : K) (h : radius (a,c) = 1) :
    0 < (Matrix.fromBlocks (unjac e a c) 0 0 (1 : Matrix (Fin n) (Fin n) K)).det := by
  rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one,det_unjac e a c h]
  exact inv_pos.mpr he

theorem approaches (a c : K) (h : radius (a,c) = 1) (x : Fin n → K) (hx : StrictMono x) :
    ∃ d : K, 0 < d ∧ ∀ e, 0 < e → e < d → ∃ U : OpenChart K 1 n,
      U.val = chart e a c x := by
  have w : 0 < |c|+1 := by positivity
  refine ⟨1/(|c|+1),one_div_pos.mpr w,?_⟩
  intro e he hb
  apply open_chart he.ne' h _ x hx
  have hlt := (lt_div_iff₀ w).mp hb
  have kn := (mul_lt_mul_of_pos_left (lt_add_of_pos_right |c| zero_lt_one) he).trans hlt
  rw [← abs_of_pos he,mul_comm |e|,← abs_mul,mul_comm c] at kn
  have q := (abs_lt.mp kn).1
  linarith

#print axioms det_jac
#print axioms det_unjac
#print axioms inverse
#print axioms grouped_orientation
#print axioms approaches
end TwoAerial.Polar

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

