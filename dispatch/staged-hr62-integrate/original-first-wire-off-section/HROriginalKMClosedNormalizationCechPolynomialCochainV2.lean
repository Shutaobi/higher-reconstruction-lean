import HROriginalKMClosedNormalizationCechLocalPolynomialLift
import HROriginalKMClosedNormalizationCechSolution

/-! The compatible sections from the five actual normalization
components lift to the original polynomial read on each V
affine chart, with all matching node equations used verbatim. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre HROriginalKMClosedAdjacentVPair
universe u
variable (K : Type u) [Field K]

structure ClosedNativeNormalizationPolynomialCochain (s : ClosedNativeNormalizationZero K) : Type u where
  P : Fin 5 → ClosedVPivotPoly K
  left : ∀ j : Fin 4, closedVAxisRead K false 0 (P j.castSucc) = s.L j
  right : ∀ j : Fin 4, closedVAxisRead K true 0 (P j.succ) = s.R j
  fifthTwo : closedVAxisRead K true 1 (P 2) = s.fifthTwo
  fifthThree : closedVAxisRead K false 1 (P 3) = s.fifthThree
  fifthTorus : ∀ r : Fin 5, (r=0 ∨ r=1 ∨ r=4) →
    closedVReferenceInvert K (closedVToTorusPoly K r (P r)) = s.fifthTorus r

private theorem closedVPointValue_zero_constant (P : Polynomial K) :
    closedVPointValue K 0 P = Polynomial.constantCoeff P := by
  have e : closedVPointValue K 0 = Polynomial.constantCoeff := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [closedVPointValue_C, Polynomial.constantCoeff_apply]
    · simp [closedVPointValue_X, Polynomial.constantCoeff_apply]
  exact DFunLike.congr_fun e P

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1)
include c i hi

theorem closedNativeNormalizationPolynomialCochain_exists (s : ClosedNativeNormalizationZero K)
    (h : ∀ j, closedNativeNormalizationNodeDefect K s j = 0)
    (h₃ : closedNativeNormalizationVThreeDefect K s = 0) :
    Nonempty (ClosedNativeNormalizationPolynomialCochain K s) := by
  have e₀ : closedVPointValue K 0 (s.R 0) = closedVPointValue K 0 (s.L 1) := sub_eq_zero.mp (h 0)
  have e₁ : closedVPointValue K 0 (s.L 2) = closedVPointValue K 0 (s.R 1) := (sub_eq_zero.mp (h 1)).symm
  have e₂ : closedVPointValue K 0 (s.R 2) = closedVPointValue K 0 (s.L 3) := sub_eq_zero.mp (h 2)
  have e₃ : closedVPointValue K 1 (s.L 2) = closedVPointValue K 0 s.fifthTwo := sub_eq_zero.mp (h 3)
  have e₄ : closedVPointValue K 1 (s.R 2) = closedVPointValue K 0 s.fifthThree := sub_eq_zero.mp h₃
  have e₀' := e₀
  rw [closedVPointValue_zero_constant,closedVPointValue_zero_constant] at e₀'
  obtain ⟨P₀,p₀L,p₀T⟩ := closedVOuterNormalizationPolynomialLift K c i hi 0 (Or.inl rfl) (s.L 0) (s.fifthTorus 0)
  obtain ⟨P₁,p₁R,p₁L,p₁T⟩ := closedVOriginNormalizationPolynomialLift K c i hi (s.R 0) (s.L 1) (s.fifthTorus 1) e₀'
  obtain ⟨P₂,p₂L,p₂R,p₂F⟩ := closedVNodalNormalizationPolynomialLift K c i hi true (s.L 2) (s.R 1) s.fifthTwo e₁ e₃
  obtain ⟨P₃,p₃R,p₃L,p₃F⟩ := closedVNodalNormalizationPolynomialLift K c i hi false (s.R 2) (s.L 3) s.fifthThree e₂ e₄
  obtain ⟨P₄,p₄R,p₄T⟩ := closedVOuterNormalizationPolynomialLift K c i hi 4 (Or.inr rfl) (s.R 3) (s.fifthTorus 4)
  let P : Fin 5 → ClosedVPivotPoly K := fun r => match r.val with
    | 0 => P₀
    | 1 => P₁
    | 2 => P₂
    | 3 => P₃
    | _ => P₄
  refine ⟨⟨P,?_,?_,p₂F,p₃F,?_⟩⟩
  · intro j
    fin_cases j
    · exact p₀L
    · exact p₁L
    · exact p₂L
    · exact p₃L
  · intro j
    fin_cases j
    · exact p₁R
    · exact p₂R
    · exact p₃R
    · exact p₄R
  · intro r hr
    rcases hr with h | h | h <;> subst r
    · exact p₀T
    · exact p₁T
    · exact p₄T

#print axioms closedNativeNormalizationPolynomialCochain_exists
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
