import D5ActualCentralMcKayD5AmbientOrbitFiniteCutoffCoeff

/-! The bounded polynomial part of the invariant upper ring is read
by a genuinely finite cutoff in the same original axes. This statement
does not use the limiting lift or identify a geometric central model. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalD5AmbientOrbitCutoff_image_of_degree_bound
    (i z : K) (hi : i ^ 2 = -1) (hord : orderOf z = 6)
    (s : D5McKayUpperRing K)
    (hr : originalD5UpperRotation K z z⁻¹ s = s)
    (hs : originalD5UpperReflection K s = s) (D : ℕ)
    (hbound : ∀ e : Bool →₀ ℕ, D < originalD5UpperTotalDegree e →
      MvPowerSeries.coeff (R := K) e s = 0) :
    originalD5McKayUpperAmbient K i (originalD5AmbientOrbitCutoff K i s D) = s := by
  apply MvPowerSeries.ext
  intro e
  rw [originalD5AmbientOrbitCutoff_image_coeff K i z hi hord s hr hs D e]
  by_cases he : originalD5UpperTotalDegree e ≤ D
  · exact if_pos he
  · rw [if_neg he, hbound e (Nat.lt_of_not_ge he)]

#print axioms originalD5AmbientOrbitCutoff_image_of_degree_bound

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
