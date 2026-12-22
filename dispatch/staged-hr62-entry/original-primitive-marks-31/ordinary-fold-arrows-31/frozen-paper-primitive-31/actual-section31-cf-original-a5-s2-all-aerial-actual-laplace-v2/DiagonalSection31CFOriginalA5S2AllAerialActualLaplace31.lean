import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialActualJacobianMinor31
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Laplace reduction for the actual normalized all-aerial S₂
collar.  Delete the sole outside-ground row using the genuine
retained coordinates, not a chosen orientation matrix. Reversing
the first, inward, scale column gives the A.5 outward sign.
This is a positive open-collar calculation only. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical BigOperators

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (h : F.Clean) (ha : 0 < F.aerials.card)
    (hAll : F.aerials = Finset.univ) (hTwo : m-F.grounds.card+1 = 2)
    (j : {j : Fin m // j ∉ F.grounds}) (y : (cfRealNearOuter31 F h).X (K:=ℝ))
    (z : cf31A5PositiveAmbientBasic31 F)
    (hz : cf31A5ActualPositiveAdmissible31 F h (cf31A5PositiveAmbientInput31 F h ha y z))

include hz in
theorem cf31A5AllAerialActualJacobian_det31 :
    (cf31A5AllAerialActualJacobian31 F h ha hAll hTwo y z).det =
      (-1 : ℝ)^((cf31A5AllAerialJacobianOutside31 F hTwo j).val) *
        (-((-1 : ℝ)^F.before) / (z.val.2^2)) := by
  classical
  let A := cf31A5AllAerialActualJacobian31 F h ha hAll hTwo y z
  let p := cf31A5AllAerialJacobianOutside31 F hTwo j
  change A.det = (-1 : ℝ)^p.val * (-((-1 : ℝ)^F.before) / (z.val.2^2))
  rw [Matrix.det_succ_column A 0,Finset.sum_eq_single p]
  · have hMi : A.submatrix p.succAbove
        (0 : Fin (CF31A5AllAerialInnerDim31 F+1)).succAbove =
          (1 : Matrix (Fin (CF31A5AllAerialInnerDim31 F)) (Fin (CF31A5AllAerialInnerDim31 F)) ℝ) :=
      cf31A5AllAerialActualJacobian_minor31 F h ha hAll hTwo j y z hz
    have hP : A p 0 = -((-1 : ℝ)^F.before) / (z.val.2^2) :=
      cf31A5AllAerialActualJacobian_normalPivot31 F h ha hAll hTwo j y z hz
    rw [hMi,Matrix.det_one,hP]
    simp
  · intro i _ ne
    have hZ : A i 0 = 0 :=
      cf31A5AllAerialActualJacobian_normalOffPivot31 F h ha hAll hTwo j y z hz i ne
    rw [hZ,mul_zero,zero_mul]
  · intro ne
    exact False.elim (ne (Finset.mem_univ p))

include j hz in
theorem cf31A5AllAerialActualJacobian_outward31 :
    -(cf31A5AllAerialActualJacobian31 F h ha hAll hTwo y z).det =
      (-1 : ℝ)^(F.before*F.grounds.card + F.before + F.grounds.card) / (z.val.2^2) := by
  rw [cf31A5AllAerialActualJacobian_det31 F h ha hAll hTwo j y z hz,
    cf31A5AllAerialJacobianOutside_val31 F hTwo j]
  have even : (-1 : ℝ)^(2*b) = 1 := by
    rw [pow_mul]
    norm_num
  have parity : (-1 : ℝ)^(j.val.val + F.before) =
      (-1 : ℝ)^(F.before*F.grounds.card + F.before + F.grounds.card) := by
    rcases cf31A5AllAerialOutsideGround_rank31 F hTwo j with ⟨h₀,hj⟩ | ⟨h₁,hj⟩
    · have e : j.val.val+F.before = F.before*F.grounds.card + F.before + F.grounds.card := by
        rw [h₀,hj]
        omega
      exact congrArg (fun n : ℕ => (-1 : ℝ)^n) e
    · have e : F.before*F.grounds.card + F.before + F.grounds.card = 2*F.grounds.card+1 := by
        rw [h₁,one_mul]
        omega
      have s : (-1 : ℝ)^(2*F.grounds.card) = 1 := by
        rw [pow_mul]
        norm_num
      rw [e,pow_succ,s,hj,h₁]
      norm_num
  calc
    _ = (-1 : ℝ)^(j.val.val + F.before) / (z.val.2^2) := by
      rw [pow_add (-1 : ℝ) (2*b) j.val.val,even,one_mul,
        pow_add (-1 : ℝ) j.val.val F.before]
      simp only [div_eq_mul_inv]
      ring
    _ = _ := congrArg (fun u : ℝ => u/(z.val.2^2)) parity

#print axioms cf31A5AllAerialActualJacobian_det31
#print axioms cf31A5AllAerialActualJacobian_outward31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
