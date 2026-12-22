import D5ActualOriginalSixthFibreQuotient

/-! The actual fixed-Z equation comes from one nonzero polynomial
before localization, even if the specialized principal open is empty.
This reuses the actual quotient and does not presume its target is reduced. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthArcPolynomial
open GenericDoubleRoot Weyl Singular
universe u
variable {K F : Type u} [Field K] [CharZero K] [Field F]
variable (c i : K) (hi : i ^ 2 = -1) (ρ : Local.BaseRing c →+* F)

private theorem bool_X_true_sub_C_ne_zero (a : F) :
    (MvPolynomial.X true - MvPolynomial.C a : MvPolynomial Bool F) ≠ 0 := by
  intro h
  let e : MvPolynomial Bool F →+* F := MvPolynomial.eval (fun _ => a + 1)
  have he := congrArg e h
  have h₁ : e (MvPolynomial.X true) = a + 1 := MvPolynomial.eval_X _ _
  have h₂ : e (MvPolynomial.C a) = a := MvPolynomial.eval_C _ _
  rw [map_sub, h₁, h₂, map_zero, add_sub_cancel_left] at he
  exact one_ne_zero he

def originalSixthFibreZBeforeLocalization : MvPolynomial Bool F :=
  MvPolynomial.X true - MvPolynomial.C (originalSixthFibreFixedZ c i hi ρ)

theorem originalSixthFibreZBeforeLocalization_ne_zero :
    originalSixthFibreZBeforeLocalization c i hi ρ ≠ 0 :=
  bool_X_true_sub_C_ne_zero _

theorem originalSixthFibreZBeforeLocalization_read :
    algebraMap (MvPolynomial Bool F) (OriginalSixthFibrePolynomialOpen c ρ)
        (originalSixthFibreZBeforeLocalization c i hi ρ) =
      originalSixthFibreZEquation c i hi ρ := by
  let j : MvPolynomial Bool F →+* OriginalSixthFibrePolynomialOpen c ρ := algebraMap _ _
  exact map_sub j _ _

def originalSixthFibreFromPolynomial : MvPolynomial Bool F →+* ActualOriginalSixthFibreRing c i hi ρ :=
  (originalSixthFibrePolynomialToFibre c i hi ρ).comp
    (algebraMap (MvPolynomial Bool F) (OriginalSixthFibrePolynomialOpen c ρ))

theorem originalSixthFibreFromPolynomial_killed :
    originalSixthFibreFromPolynomial c i hi ρ (originalSixthFibreZBeforeLocalization c i hi ρ) = 0 :=
  (congrArg (originalSixthFibrePolynomialToFibre c i hi ρ)
    (originalSixthFibreZBeforeLocalization_read c i hi ρ)).trans
    (originalSixthFibreZEquation_killed c i hi ρ)

#print axioms originalSixthFibreZBeforeLocalization_ne_zero
#print axioms originalSixthFibreZBeforeLocalization_read
#print axioms originalSixthFibreFromPolynomial_killed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthArcPolynomial
end
