import D5ActualCentralMcKayD5OriginalUpperCoeffKernel
import D5ActualCentralMcKayD5AmbientOrbitCutoffLimit

/-! At a fixed original upper coefficient, the finite substitution
kernel reads only lower coefficients below this original weight cutoff.
No topological comparison is used to pass to the limit. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]

def originalD5McKayUpperCoeffCutoff (i : K) (e : Bool →₀ ℕ) : ℕ :=
  (originalD5McKayUpperCoeffKernel_finite K i e).toFinset.sup
    (fun d => Finsupp.weight originalD5AmbientOrbitWeight d)

theorem originalD5McKayUpperCoeffKernel_weight_le_cutoff (i : K) (e : Bool →₀ ℕ)
    (d : Chart.Axis →₀ ℕ) (h : originalD5McKayUpperCoeffKernel K i e d ≠ 0) :
    Finsupp.weight originalD5AmbientOrbitWeight d ≤ originalD5McKayUpperCoeffCutoff K i e := by
  have hd : d ∈ (originalD5McKayUpperCoeffKernel_finite K i e).toFinset :=
    (Set.Finite.mem_toFinset _).2 h
  exact Finset.le_sup (f := fun x => Finsupp.weight originalD5AmbientOrbitWeight x) hd

theorem originalD5McKayUpperAmbient_limit_coeff_eq_cutoff (i : K) (s : D5McKayUpperRing K)
    (e : Bool →₀ ℕ) {D : ℕ} (hD : originalD5McKayUpperCoeffCutoff K i e ≤ D) :
    MvPowerSeries.coeff (R := K) e (originalD5McKayUpperAmbient K i (originalD5AmbientOrbitCutoffLimit K i s)) =
      MvPowerSeries.coeff (R := K) e
        (originalD5McKayUpperAmbient K i (originalD5AmbientOrbitCutoff K i s D)) := by
  simp only [originalD5McKayUpperAmbient_coeff_finsum]
  apply congrArg (fun a : (Chart.Axis →₀ ℕ) → K => finsum a)
  funext d
  by_cases h : originalD5McKayUpperCoeffKernel K i e d = 0
  · simp only [h, smul_zero]
  · have hd : Finsupp.weight originalD5AmbientOrbitWeight d ≤ D :=
      (originalD5McKayUpperCoeffKernel_weight_le_cutoff K i e d h).trans hD
    rw [originalD5AmbientOrbitCutoff_coeff_eq_limit K i s d hd]

#print axioms originalD5McKayUpperCoeffKernel_weight_le_cutoff
#print axioms originalD5McKayUpperAmbient_limit_coeff_eq_cutoff
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
