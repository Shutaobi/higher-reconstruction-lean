import HigherReconstruction.DiagonalSection31CFOriginalA8SignedChartPiece31
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Two given corner charts overlap in the literal original A.8
interior. The maps to the normalized first-aerial chart agree as
germs after the actual transition. Transport the same ordered
harmonic coefficient (and its orientation-corrected density) by that
transition, not by an unrelated identification of graph values. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open Filter Topology
open scoped Classical

variable {b n : ℕ}

private theorem cf31A8OrientedCoefficient_absFrame31
    (G : Graph b n) (f : Chart ℝ b n → Chart ℝ b n)
    (F : Chart ℝ b n → Chart ℝ b n →L[ℝ] Chart ℝ b n)
    (a : Chart ℝ b n → ℝ) (y : Chart ℝ b n)
    (ha : a y = cf31NormalizedA8WedgeEval G (f y) (fun q => F y (Pi.single q 1))) :
    cf31A8OrientedCoefficient F a y = cf31AmbientNormalizedA8 G (f y) * |(F y).det| := by
  by_cases h : 0 ≤ (F y).det
  · rw [cf31A8OrientedCoefficient, if_pos h, ha, cf31NormalizedA8Wedge_derivativeFrame31,
      abs_of_nonneg h]
  · rw [cf31A8OrientedCoefficient, if_neg h, ha, cf31NormalizedA8Wedge_derivativeFrame31,
      abs_of_neg (lt_of_not_ge h), mul_neg]

theorem cf31OriginalA8_overlapOrientedCoefficient31
    (G : Graph b n)
    (f₁ f₂ t : Chart ℝ b n → Chart ℝ b n)
    (F₁ F₂ : Chart ℝ b n → Chart ℝ b n →L[ℝ] Chart ℝ b n)
    (T : Chart ℝ b n →L[ℝ] Chart ℝ b n)
    (a₁ a₂ : Chart ℝ b n → ℝ) (y : Chart ℝ b n)
    (hg : f₁ =ᶠ[𝓝 y] f₂ ∘ t)
    (h₁ : HasFDerivAt f₁ (F₁ y) y) (h₂ : HasFDerivAt f₂ (F₂ (t y)) (t y))
    (ht : HasFDerivAt t T y)
    (ha₁ : a₁ y = cf31NormalizedA8WedgeEval G (f₁ y) (fun q => F₁ y (Pi.single q 1)))
    (ha₂ : a₂ (t y) =
      cf31NormalizedA8WedgeEval G (f₂ (t y)) (fun q => F₂ (t y) (Pi.single q 1))) :
    a₁ y = a₂ (t y) * T.det ∧
      cf31A8OrientedCoefficient F₁ a₁ y = cf31A8OrientedCoefficient F₂ a₂ (t y) * |T.det| := by
  have hvalue : f₁ y = f₂ (t y) := by
    change y ∈ {v | f₁ v = (f₂ ∘ t) v}
    exact mem_of_mem_nhds (s := {v | f₁ v = (f₂ ∘ t) v}) hg
  have hcomp : HasFDerivAt f₁ ((F₂ (t y)).comp T) y :=
    (h₂.comp y ht).congr_of_eventuallyEq hg
  have hF : F₁ y = (F₂ (t y)).comp T := h₁.unique hcomp
  have hdet : (F₁ y).det = (F₂ (t y)).det * T.det := by
    rw [hF]
    change LinearMap.det
        ((F₂ (t y) : Chart ℝ b n →ₗ[ℝ] Chart ℝ b n).comp
          (T : Chart ℝ b n →ₗ[ℝ] Chart ℝ b n)) = _
    exact LinearMap.det_comp _ _
  constructor
  · calc
      a₁ y = cf31AmbientNormalizedA8 G (f₁ y) * (F₁ y).det :=
        ha₁.trans (cf31NormalizedA8Wedge_derivativeFrame31 G (f₁ y) (F₁ y))
      _ = (cf31AmbientNormalizedA8 G (f₂ (t y)) * (F₂ (t y)).det) * T.det := by
        rw [hvalue, hdet, mul_assoc]
      _ = a₂ (t y) * T.det :=
        congrArg (fun z : ℝ => z * T.det)
          (ha₂.trans (cf31NormalizedA8Wedge_derivativeFrame31 G (f₂ (t y)) (F₂ (t y)))).symm
  · calc
      cf31A8OrientedCoefficient F₁ a₁ y =
          cf31AmbientNormalizedA8 G (f₁ y) * |(F₁ y).det| :=
        cf31A8OrientedCoefficient_absFrame31 G f₁ F₁ a₁ y ha₁
      _ = (cf31AmbientNormalizedA8 G (f₂ (t y)) * |(F₂ (t y)).det|) * |T.det| := by
        rw [hvalue, hdet, abs_mul, mul_assoc]
      _ = cf31A8OrientedCoefficient F₂ a₂ (t y) * |T.det| :=
        congrArg (fun z : ℝ => z * |T.det|)
          (cf31A8OrientedCoefficient_absFrame31 G f₂ F₂ a₂ (t y) ha₂).symm

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_overlapOrientedCoefficient31
