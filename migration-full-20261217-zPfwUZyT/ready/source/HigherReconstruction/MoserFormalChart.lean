import HigherReconstruction.MoserFormalMatrix
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-! A regular finite matrix chart at a parameter has an actual
coefficient-series right inverse around that parameter. The inverse
is taken in Mat(k[[z]]), not by assuming a rational section exists. -/

noncomputable section
namespace HigherReconstruction.Moser.FormalFlow

open Matrix PowerSeries
open scoped Matrix

variable {k o i : Type*} [Field k] [Fintype o] [DecidableEq o] [Fintype i]

def formalParam (t₀ : k) : PowerSeries k := C t₀ + X

def formalPencil (A B : Matrix o i k) (t₀ : k) : Matrix o i (PowerSeries k) :=
  fun x y => (1-formalParam t₀) * C (A x y) + formalParam t₀ * C (B x y)

omit [Fintype o] [DecidableEq o] [Fintype i] in
theorem chart_constant (A B : Matrix o i k) (t₀ : k) :
    (formalPencil A B t₀).map constantCoeff = (1-t₀) • A + t₀ • B := by
  apply Matrix.ext
  intro x y
  simp [formalPencil,formalParam,Matrix.smul_apply,smul_eq_mul]

def formalSection (A B : Matrix o i k) (C₀ : Matrix i o k) (t₀ : k) :
    Matrix i o (PowerSeries k) :=
  C₀.map C * (formalPencil A B t₀ * C₀.map C)⁻¹

theorem formal_chart_unit (A B : Matrix o i k) (C₀ : Matrix i o k) (t₀ : k)
    (good : (((1-t₀) • A + t₀ • B) * C₀).det ≠ 0) :
    IsUnit (formalPencil A B t₀ * C₀.map C).det := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  change IsUnit (PowerSeries.constantCoeff (formalPencil A B t₀ * C₀.map C).det)
  have ec := (PowerSeries.constantCoeff (R:=k)).map_det (formalPencil A B t₀ * C₀.map C)
  rw [ec]
  change IsUnit ((formalPencil A B t₀ * C₀.map C).map PowerSeries.constantCoeff).det
  rw [Matrix.map_mul, chart_constant]
  have e : (C₀.map C).map constantCoeff = C₀ := by
    apply Matrix.ext
    intro x y
    exact constantCoeff_C _
  rw [e]
  exact isUnit_iff_ne_zero.mpr good

theorem formal_chart_right (A B : Matrix o i k) (C₀ : Matrix i o k) (t₀ : k)
    (good : (((1-t₀) • A + t₀ • B) * C₀).det ≠ 0) :
    formalPencil A B t₀ * formalSection A B C₀ t₀ = 1 := by
  unfold formalSection
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (formal_chart_unit A B C₀ t₀ good)]

theorem formal_chart_velocity (A B : Matrix o i k) (C₀ : Matrix i o k) (t₀ : k)
    (good : (((1-t₀) • A + t₀ • B) * C₀).det ≠ 0) (v : o → k) :
    formalPencil A B t₀ *ᵥ (formalSection A B C₀ t₀ *ᵥ (fun j => C (v j))) =
      (fun j => C (v j)) := by
  rw [Matrix.mulVec_mulVec, formal_chart_right _ _ _ _ good, Matrix.one_mulVec]

#print axioms formal_chart_velocity

end HigherReconstruction.Moser.FormalFlow
