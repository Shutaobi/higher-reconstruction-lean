import D5ActualCentralMcKayD5AmbientOrbitFiniteCutoffSupportImage

/-! The finite original orbit cutoff reads exactly the input's
coefficient up to the stated total degree. No convergence or
surjectivity is used in this finite coefficient statement. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open scoped BigOperators
universe u
variable (K : Type u) [Field K]
local notation "U" => D5McKayUpperRing K

private theorem originalD5UpperCoeffMonomial_sum_coeff (s : U)
    (T : Finset (Bool →₀ ℕ)) (e : Bool →₀ ℕ) :
    MvPowerSeries.coeff (R := K) e (∑ d ∈ T, originalD5UpperCoeffMonomial K s d) =
      if e ∈ T then MvPowerSeries.coeff (R := K) e s else 0 := by
  classical
  rw [map_sum]
  by_cases he : e ∈ T
  · rw [if_pos he, Finset.sum_eq_single e]
    · exact MvPowerSeries.coeff_monomial_same e _
    · intro b _ hb
      exact MvPowerSeries.coeff_monomial_ne (Ne.symm hb) _
    · intro h
      exact (h he).elim
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro b hb
    exact MvPowerSeries.coeff_monomial_ne
      (fun h : e = b => he (h.symm ▸ hb)) _

theorem originalD5AmbientOrbitCutoff_image_coeff [CharZero K] (i z : K) (hi : i ^ 2 = -1)
    (hord : orderOf z = 6) (s : U) (hr : originalD5UpperRotation K z z⁻¹ s = s)
    (hs : originalD5UpperReflection K s = s) (D : ℕ) (e : Bool →₀ ℕ) :
    MvPowerSeries.coeff (R := K) e
      (originalD5McKayUpperAmbient K i (originalD5AmbientOrbitCutoff K i s D)) =
      if originalD5UpperTotalDegree e ≤ D then MvPowerSeries.coeff (R := K) e s else 0 := by
  classical
  rw [originalD5AmbientOrbitCutoff_image_boundedSupport K i hi s hs D]
  rw [originalD5UpperCoeffMonomial_sum_coeff]
  have hmem := originalD5UpperFixed_boundedOrbitSupport_mem K z hord s hr hs D e
  by_cases hD : originalD5UpperTotalDegree e ≤ D
  · rw [if_pos hD]
    by_cases hz : MvPowerSeries.coeff (R := K) e s = 0
    · simp only [hz, ite_self]
    · rw [if_pos (hmem.2 ⟨hD, hz⟩)]
  · rw [if_neg hD, if_neg (fun hm => hD (hmem.1 hm).1)]

#print axioms originalD5AmbientOrbitCutoff_image_coeff
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
