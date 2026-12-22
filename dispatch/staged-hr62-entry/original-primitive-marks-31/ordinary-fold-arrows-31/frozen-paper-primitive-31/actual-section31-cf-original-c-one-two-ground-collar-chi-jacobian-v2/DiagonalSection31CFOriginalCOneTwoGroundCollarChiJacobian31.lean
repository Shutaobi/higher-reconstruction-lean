import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundCollarAngleOrientation31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoOpenEllipseChi31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoFactorCoordinateMeasure31
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A true substitution on the open ground-pair facet of the original
ordered C⁺₁,₂. Its native angle is the one in the checked ground-pair
collar. Its affine χ parameter is the one on the existing ordered
C⁺₁,₁ factor. This is the induced real coordinate integral in the
positive outward-first parameter, not a global Stokes assertion. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open MeasureTheory
attribute [local instance] cf31OriginalFactorMeasurableSpace31

theorem cf31COneTwoGroundCollarRate_pos31 (θ : ℝ)
    (hθ : θ ∈ Set.Ioo (0:ℝ) Real.pi) :
    0 < cf31COneTwoGroundCollarRate31 θ := by
  exact div_pos (Real.sqrt_pos.mpr (by norm_num))
    (pow_pos (cf31COneTwoGroundCollarV_pos31 θ hθ.1 hθ.2) 2)

private theorem cf31COneTwoGroundCollarChi_hasDerivWithinOpen31 (θ : ℝ)
    (hθ : θ ∈ Set.Ioo (0:ℝ) Real.pi) :
    HasDerivWithinAt cf31COneTwoGroundCollarChi31 (cf31COneTwoGroundCollarRate31 θ)
      (Set.Ioo (0:ℝ) Real.pi) θ :=
  (cf31COneTwoGroundCollarChi_hasDerivAt31 θ
    (cf31COneTwoGroundCollarV_pos31 θ hθ.1 hθ.2)).hasDerivWithinAt

theorem cf31COneTwoGroundCollarChi_strictMono31 :
    StrictMonoOn cf31COneTwoGroundCollarChi31 (Set.Ioo (0:ℝ) Real.pi) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo (𝕜 := ℝ) (0:ℝ) Real.pi)
  · intro θ hθ
    exact (cf31COneTwoGroundCollarChi_hasDerivWithinOpen31 θ hθ).continuousWithinAt
  · intro θ hθ
    have hθ' : θ ∈ Set.Ioo (0:ℝ) Real.pi := interior_subset hθ
    have hD := cf31COneTwoGroundCollarChi_hasDerivAt31 θ
      (cf31COneTwoGroundCollarV_pos31 θ hθ'.1 hθ'.2)
    rw [hD.deriv]
    exact cf31COneTwoGroundCollarRate_pos31 θ hθ'

/-- Onto the literal all-real C⁺₁,₁ coordinate. Recover the angle from
the same normalized pair using arccos only as an inverse on (0,π);
no derivative at ±1 is used. -/
theorem cf31COneTwoGroundCollarChi_image31 :
    cf31COneTwoGroundCollarChi31 '' Set.Ioo (0:ℝ) Real.pi = Set.univ := by
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro χ _
  let y := cf31COneTwoGroundOpenEllipseChi31.symm χ
  let u := y.val.1
  let v := y.val.2
  have hv : 0 < v := y.property.1
  have hm : u^2+2*v^2=1 := by
    have h := y.property.2
    change (1:ℝ)*u^2+2*v^2=1 at h
    rw [one_mul] at h
    exact h
  have hu2 : u^2<1 := by
    have h := pow_pos hv 2
    linarith only [hm,h]
  have hl : -1<u := by
    by_contra! e
    have h : (1:ℝ)^2 ≤ (-u)^2 :=
      pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num)
        (show (1:ℝ) ≤ -u by linarith only [e]) 2
    rw [one_pow,neg_sq] at h
    exact (not_le_of_gt hu2) h
  have hr : u<1 := by
    by_contra! e
    have h : (1:ℝ)^2 ≤ u^2 :=
      pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) e 2
    rw [one_pow] at h
    exact (not_le_of_gt hu2) h
  let θ := Real.arccos u
  have h₀ : 0 < θ := Real.arccos_pos.mpr hr
  have hπ : θ < Real.pi := lt_of_le_of_ne (Real.arccos_le_pi u)
    (fun e => (not_le_of_gt hl) (Real.arccos_eq_pi.mp e))
  have eU : Real.cos θ = u := Real.cos_arccos hl.le hr.le
  have eV2 : (cf31COneTwoGroundCollarV31 θ)^2 = v^2 := by
    have h := Real.sin_sq_add_cos_sq θ
    rw [eU] at h
    unfold cf31COneTwoGroundCollarV31
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [hm,h]
  have eV := congrArg Real.sqrt eV2
  rw [Real.sqrt_sq (cf31COneTwoGroundCollarV_pos31 θ h₀ hπ).le,Real.sqrt_sq hv.le] at eV
  have hread : -u/v = χ := (cf31COneTwoGroundOpenEllipseChi_symmRead31 χ).2
  refine ⟨θ,⟨h₀,hπ⟩,?_⟩
  unfold cf31COneTwoGroundCollarChi31
  rw [eU,eV]
  exact hread

def cf31COneTwoGroundCollarReferenceDensity31 (χ : ℝ) : ℝ :=
  (2/(1+χ^2))/(2*Real.pi)

def cf31COneTwoGroundCollarAngularDensity31 (θ : ℝ) : ℝ :=
  cf31COneTwoGroundCollarRate31 θ *
    cf31COneTwoGroundCollarReferenceDensity31 (cf31COneTwoGroundCollarChi31 θ)

theorem cf31COneTwoGroundCollarReferenceDensity_integrable31 :
    Integrable cf31COneTwoGroundCollarReferenceDensity31 := by
  have h := integrable_inv_one_add_sq.const_mul (2:ℝ)
  simpa only [cf31COneTwoGroundCollarReferenceDensity31,div_eq_mul_inv] using
    h.div_const (2*Real.pi)

theorem cf31COneTwoGroundCollarAngularDensity_integrable31 :
    IntegrableOn cf31COneTwoGroundCollarAngularDensity31 (Set.Ioo (0:ℝ) Real.pi) := by
  have h := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    (measurableSet_Ioo : MeasurableSet (Set.Ioo (0:ℝ) Real.pi))
    cf31COneTwoGroundCollarChi_hasDerivWithinOpen31
    cf31COneTwoGroundCollarChi_strictMono31.injOn cf31COneTwoGroundCollarReferenceDensity31
  rw [cf31COneTwoGroundCollarChi_image31,integrableOn_univ] at h
  refine (h.mp cf31COneTwoGroundCollarReferenceDensity_integrable31).congr_fun ?_ measurableSet_Ioo
  intro θ hθ
  change |cf31COneTwoGroundCollarRate31 θ| *
      cf31COneTwoGroundCollarReferenceDensity31 (cf31COneTwoGroundCollarChi31 θ) =
    cf31COneTwoGroundCollarRate31 θ *
      cf31COneTwoGroundCollarReferenceDensity31 (cf31COneTwoGroundCollarChi31 θ)
  rw [abs_of_pos (cf31COneTwoGroundCollarRate_pos31 θ hθ)]

/-- The original factor measure is used, not ambient measure on a
zero locus in ℝ². The strictly positive derivative removes abs, not
the geometric outward sign, which is separately proved by 10539. -/
theorem cf31COneTwoGroundCollarAngularDensity_integral31 :
    (∫ θ in Set.Ioo (0:ℝ) Real.pi, cf31COneTwoGroundCollarAngularDensity31 θ) =
      ∫ x, cf31COneTwoOneEdgeNormalized31 x
        ∂(cf31OriginalFactorVolume31 cf31COneTwoOneEdgeFactor31) := by
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioo : MeasurableSet (Set.Ioo (0:ℝ) Real.pi))
    cf31COneTwoGroundCollarChi_hasDerivWithinOpen31
    cf31COneTwoGroundCollarChi_strictMono31.injOn cf31COneTwoGroundCollarReferenceDensity31
  rw [cf31COneTwoGroundCollarChi_image31,Measure.restrict_univ] at h
  calc
    _ = ∫ θ in Set.Ioo (0:ℝ) Real.pi, |cf31COneTwoGroundCollarRate31 θ| •
          cf31COneTwoGroundCollarReferenceDensity31 (cf31COneTwoGroundCollarChi31 θ) := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      intro θ hθ
      change cf31COneTwoGroundCollarRate31 θ *
          cf31COneTwoGroundCollarReferenceDensity31 (cf31COneTwoGroundCollarChi31 θ) =
        |cf31COneTwoGroundCollarRate31 θ| *
          cf31COneTwoGroundCollarReferenceDensity31 (cf31COneTwoGroundCollarChi31 θ)
      rw [abs_of_pos (cf31COneTwoGroundCollarRate_pos31 θ hθ)]
    _ = ∫ χ : ℝ, cf31COneTwoGroundCollarReferenceDensity31 χ := h.symm
    _ = _ := cf31COneTwoFactorCoordinate_integral31.symm

#print axioms cf31COneTwoGroundCollarChi_strictMono31
#print axioms cf31COneTwoGroundCollarChi_image31
#print axioms cf31COneTwoGroundCollarReferenceDensity_integrable31
#print axioms cf31COneTwoGroundCollarAngularDensity_integrable31
#print axioms cf31COneTwoGroundCollarAngularDensity_integral31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
end
