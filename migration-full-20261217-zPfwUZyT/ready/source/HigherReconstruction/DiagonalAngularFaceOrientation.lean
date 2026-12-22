import HigherReconstruction.DiagonalAngularFaceManyDomain
import HigherReconstruction.DiagonalAngularFaceTwoOrientation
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

namespace CFOrientation
/- CF Appendix A.5–A.6 (arXiv:math/0501540, printed pp.27–28).
For z₁=i the old basis is (q_x,q_y,grounds in increasing order).
For the type-II single-mark cluster use (e,y,ordered quotient grounds).
For the type-I pair use (e,θ,ordered original grounds).
The boundary is e=0 with interior e>0, so the outward vector is -∂e. -/

def outward {J : Type*} [DecidableEq J] : Matrix (Fin 1 ⊕ J) (Fin 1 ⊕ J) K :=
  Matrix.fromBlocks (-(1 : Matrix (Fin 1) (Fin 1) K)) 0 0 1

theorem outward_det {J : Type*} [DecidableEq J] [Fintype J] :
    (outward (K:=K) (J:=J)).det = -1 := by
  rw [outward,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one,Matrix.det_fin_one]
  simp

theorem outward_mul {J : Type*} [DecidableEq J] [Fintype J]
    (M : Matrix (Fin 1 ⊕ J) (Fin 1 ⊕ J) K) :
    (M * outward).det = -M.det := by rw [Matrix.det_mul,outward_det,mul_neg_one]

def group (j : Fin n) : Fin 3 ⊕ {i : Fin n // i ≠ j} ≃ Fin 2 ⊕ Fin n where
  toFun
    | .inl i => if h : i.val < 2 then .inl ⟨i.val,h⟩ else .inr j
    | .inr i => .inr i.val
  invFun
    | .inl i => .inl ⟨i.val,by omega⟩
    | .inr i => if h : i = j then .inl 2 else .inr ⟨i,h⟩
  left_inv := by
    intro i
    rcases i with i|⟨i,h⟩
    · fin_cases i <;> simp
    · simp [h]
  right_inv := by
    intro i
    rcases i with i|i
    · have h : i.val < 2 := i.isLt
      simp [h]
    · by_cases h : i = j
      · subst i
        simp
      · simp [h]

/-- Exterior ground labels are carried by the same regrouping in the
old and new charts. Thus their permutation sign cancels, not merely
for a cluster at the beginning of the ordered real chamber. -/
def realOrdered (j : Fin n) (e y : K) : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) K :=
  (Matrix.fromBlocks (ManyGrounds.jac e y) 0 0
    (1 : Matrix {i : Fin n // i ≠ j} {i : Fin n // i ≠ j} K)).submatrix
      (group j).symm (group j).symm

theorem realOrdered_det (j : Fin n) (e y : K) : (realOrdered j e y).det = e := by
  rw [realOrdered,Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one,mul_one,ManyGrounds.jac_det]

def realOut {n : ℕ} : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) K :=
  Matrix.fromBlocks (!![-1,0;0,1] : Matrix (Fin 2) (Fin 2) K) 0 0 1

theorem realOut_det : (realOut (K:=K) (n:=n)).det = -1 := by
  rw [realOut,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one]
  simp [Matrix.det_fin_two]

theorem real_outward (j : Fin n) (e y : K) :
    (realOrdered j e y * realOut).det = -e := by
  rw [Matrix.det_mul,realOrdered_det,realOut_det,mul_neg_one]

def interiorOrdered (e a c : K) : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) K :=
  Matrix.fromBlocks (TwoAerial.Polar.jac e a c) 0 0 1

theorem interior_outward (e a c : K) (h : radius (a,c) = 1) :
    (interiorOrdered (n:=n) e a c * realOut).det = -e := by
  rw [Matrix.det_mul,realOut_det,mul_neg_one,interiorOrdered,
    Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one,TwoAerial.Polar.det_jac e a c h]

/-- C₂ plane quotient: before quotient, coordinates (a_x,a_y,λ,θ)
are sent to ordered plane points (p_x,p_y,q_x,q_y).  The left lower
identity is translation of both points. Removing the G₃ basis
(a_x,a_y,λ) leaves positive θ, not its negative. -/
def planePair (e a c : K) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K :=
  Matrix.fromBlocks 1 0 1 (TwoAerial.Polar.jac e a c)

theorem planePair_det (e a c : K) (h : radius (a,c) = 1) :
    (planePair e a c).det = e := by
  rw [planePair,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul,TwoAerial.Polar.det_jac e a c h]

omit [CharZero k] in
theorem cf_real_exponent (l : ℕ) : koszulSign k ((l:ℤ)*1+l+1) = -1 := by
  have h : ((l:ℤ)*1+l+1) ≡ (1:ℤ) [ZMOD 2] := by
    unfold Int.ModEq
    omega
  exact (sign_congr (k:=k) h).trans (by simp [koszulSign])

theorem real_outward_unit (j : Fin n) {e : K} (he : e ≠ 0) (y : K) :
    (realOrdered j e y * realOut).det / (realOrdered j e y).det = -1 := by
  rw [real_outward,realOrdered_det,neg_div,div_self he]

theorem interior_outward_unit {e : K} (he : e ≠ 0) (a c : K) (h : radius (a,c) = 1) :
    (interiorOrdered (n:=n) e a c * realOut).det / (interiorOrdered (n:=n) e a c).det = -1 := by
  rw [interior_outward e a c h,interiorOrdered,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,
    mul_one,TwoAerial.Polar.det_jac e a c h,neg_div,div_self he]

#print axioms real_outward_unit
#print axioms interior_outward_unit
#print axioms outward_det
#print axioms outward_mul
#print axioms realOrdered_det
#print axioms real_outward
#print axioms interior_outward
#print axioms planePair_det
#print axioms cf_real_exponent
end CFOrientation

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

