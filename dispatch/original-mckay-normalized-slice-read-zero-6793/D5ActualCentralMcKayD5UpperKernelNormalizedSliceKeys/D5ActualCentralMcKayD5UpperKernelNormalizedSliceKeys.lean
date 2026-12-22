import D5ActualCentralMcKayD5UpperKernelHomogeneous
import D5ActualCentralMcKayD5UpperKernelLeadingCoefficient

/-! For a normalized lower address, a competing nonzero kernel entry at
its leading position cannot have a larger b floor. If it does not have
a smaller floor either, the actual lower addresses coincide. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]

theorem originalD5McKayUpperKernelLeadExponent_weight (d : Chart.Axis →₀ ℕ) :
    Finsupp.weight (fun _ : Bool => (1 : ℕ)) (originalD5McKayUpperKernelLeadExponent d) =
      Finsupp.weight originalD5AmbientOrbitWeight d := by
  simp only [originalD5McKayUpperKernelLeadExponent, originalD5UpperSixLeftExponent, map_add,
    Finsupp.weight_single, smul_eq_mul, mul_one, originalD5AmbientOrbitWeight_read_axes]
  omega

theorem originalD5McKayNormalizedSlice_competingIndex_eq (i : K)
    (d p : Chart.Axis →₀ ℕ) (hd : d Chart.Axis.x ≤ 1) (hp : p Chart.Axis.x ≤ 1)
    (hb : 2 * d Chart.Axis.u + d Chart.Axis.x ≤ 2 * p Chart.Axis.u + p Chart.Axis.x)
    (h : originalD5McKayUpperCoeffKernel K i (originalD5McKayUpperKernelLeadExponent d) p ≠ 0) :
    p = d := by
  have hw : Finsupp.weight originalD5AmbientOrbitWeight p =
      Finsupp.weight originalD5AmbientOrbitWeight d :=
    (originalD5McKayUpperCoeffKernel_weight_eq K i (originalD5McKayUpperKernelLeadExponent d) p h).symm.trans
      (originalD5McKayUpperKernelLeadExponent_weight d)
  have hb' : 2 * p Chart.Axis.u + p Chart.Axis.x ≤ 2 * d Chart.Axis.u + d Chart.Axis.x := by
    apply le_of_not_gt
    intro hlt
    apply h
    apply originalD5McKayUpperCoeffKernel_zero_below_b_lead
    rw [originalD5McKayUpperKernelLeadExponent_true]
    exact hlt
  exact originalD5UpperNormalizedLeadAddress_injective_of_x_le_one p d hp hd
    (Prod.ext hw (le_antisymm hb' hb))

#print axioms originalD5McKayUpperKernelLeadExponent_weight
#print axioms originalD5McKayNormalizedSlice_competingIndex_eq
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
