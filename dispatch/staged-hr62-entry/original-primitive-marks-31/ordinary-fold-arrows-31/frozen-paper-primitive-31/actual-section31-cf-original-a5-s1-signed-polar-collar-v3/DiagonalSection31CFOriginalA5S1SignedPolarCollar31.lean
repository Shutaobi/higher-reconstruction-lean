import HigherReconstruction.DiagonalSection31CFOriginalA5S1AerialPairCoordinates31
import HigherReconstruction.DiagonalSection31CFOrderedSlotIndex31
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

/-! The actual S₁ two-aerial collar, with the distinguished first
aerial fixed at i and the next aerial written i + ρ exp(i t). Its
Cartesian slots are the first two in the original ordered slice.
The moving polar block has determinant ρ for the inward-first frame;
the unchanged coordinates give the identity. The associated
outward-first coefficient is -ρ; the frame sign after removing the
positive radial Jacobian is -1. No full compact Stokes is asserted. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open Motion.Stokes.Configuration (cf31OrderedSlotEquiv cf31OrderedSlotEquiv_position)

variable {b n : ℕ}

def cf31A5S1PolarBlock31 (ρ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, -ρ * Real.sin t; Real.sin t, ρ * Real.cos t]

theorem cf31A5S1PolarBlock_det31 (ρ t : ℝ) : (cf31A5S1PolarBlock31 ρ t).det = ρ := by
  unfold cf31A5S1PolarBlock31
  rw [Matrix.det_fin_two_of]
  calc
    _ = ρ * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    _ = ρ := by rw [Real.sin_sq_add_cos_sq,mul_one]

theorem cf31A5S1PolarChart_slots31 :
    (cf31OrderedSlotEquiv (b+1) n (.inl (0,false))).val = 0 ∧
    (cf31OrderedSlotEquiv (b+1) n (.inl (0,true))).val = 1 := by
  constructor
  · rw [cf31OrderedSlotEquiv_position]
    rfl
  · rw [cf31OrderedSlotEquiv_position]
    rfl

/-- The first column of the true derivative changes ρ, and the second
changes the planar angle. This is the same ordered moving label as
the original 7891 blow-down. -/
theorem cf31A5S1PolarChart_derivative31 (x : Chart ℝ b n) (ρ t : ℝ) :
    let F : ℝ × ℝ → ℝ × ℝ := fun z =>
      aerial (cf31A5S1PairChart x z.1 (Real.cos z.2,Real.sin z.2)) (cf31A5S1PairMoving b)
    fderiv ℝ F (ρ,t) (1,0) = (Real.cos t,Real.sin t) ∧
      fderiv ℝ F (ρ,t) (0,1) = (-ρ * Real.sin t,ρ * Real.cos t) := by
  intro F
  let P : ℝ × ℝ := (ρ,t)
  let a := ContinuousLinearMap.fst ℝ ℝ ℝ
  let d := ContinuousLinearMap.snd ℝ ℝ ℝ
  have ha : HasFDerivAt (fun z : ℝ × ℝ => z.1) a P := hasFDerivAt_fst
  have hd : HasFDerivAt (fun z : ℝ × ℝ => z.2) d P := hasFDerivAt_snd
  have hC := ha.fun_mul hd.cos
  have hS := ha.fun_mul hd.sin
  have hConst : HasFDerivAt (fun _ : ℝ × ℝ => (1:ℝ))
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) P := hasFDerivAt_const (1 : ℝ) P
  have h1 := hConst.add hS
  have H := (hC.prodMk h1).fderiv
  change fderiv ℝ F P = _ at H
  rw [H]
  constructor
  · apply Prod.ext
    · change ρ * ((-Real.sin t)*0) + Real.cos t*1 = Real.cos t
      ring
    · change 0 + (ρ * (Real.cos t*0) + Real.sin t*1) = Real.sin t
      ring
  · apply Prod.ext
    · change ρ * ((-Real.sin t)*1) + Real.cos t*0 = -ρ * Real.sin t
      ring
    · change 0 + (ρ * (Real.cos t*1) + Real.sin t*0) = ρ * Real.cos t
      ring

/-- The actual unchanged ordered cotangent block contributes determinant
one. The normal column is first, so the outward-first convention
introduces exactly one negative sign. -/
theorem cf31A5S1PolarChart_outwardCoefficient31 (ρ t : ℝ) (hρ : 0 < ρ) :
    let J := Matrix.fromBlocks (cf31A5S1PolarBlock31 ρ t)
      (0 : Matrix (Fin 2) (Slot b n) ℝ) (0 : Matrix (Slot b n) (Fin 2) ℝ)
      (1 : Matrix (Slot b n) (Slot b n) ℝ)
    J.det = ρ ∧ -J.det / ρ = -1 := by
  classical
  intro J
  have h : J.det = ρ := by
    change (Matrix.fromBlocks (cf31A5S1PolarBlock31 ρ t)
      (0 : Matrix (Fin 2) (Slot b n) ℝ) (0 : Matrix (Slot b n) (Fin 2) ℝ)
      (1 : Matrix (Slot b n) (Slot b n) ℝ)).det = ρ
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one,cf31A5S1PolarBlock_det31]
  refine ⟨h,?_⟩
  rw [h,neg_div,div_self hρ.ne']

#print axioms cf31A5S1PolarBlock_det31
#print axioms cf31A5S1PolarChart_slots31
#print axioms cf31A5S1PolarChart_derivative31
#print axioms cf31A5S1PolarChart_outwardCoefficient31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
