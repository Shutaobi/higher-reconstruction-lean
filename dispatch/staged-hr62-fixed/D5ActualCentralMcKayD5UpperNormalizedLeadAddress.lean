import D5ActualCentralMcKayD5AmbientInvariantOrbitWeights

/-! Exact arithmetic of the two numbers that will index the leading
upper coefficient of an x-normal monomial. This does not claim the
leading coefficient result for the actual substitution. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation

theorem originalD5AmbientOrbitWeight_read_axes (e : Chart.Axis →₀ ℕ) :
    Finsupp.weight originalD5AmbientOrbitWeight e =
      8 * e Chart.Axis.x + 4 * e Chart.Axis.u + 6 * e Chart.Axis.z := by
  have he : e = Finsupp.single Chart.Axis.x (e Chart.Axis.x) +
      Finsupp.single Chart.Axis.u (e Chart.Axis.u) + Finsupp.single Chart.Axis.z (e Chart.Axis.z) := by
    apply Finsupp.ext
    intro j
    cases j <;> simp
  calc
    _ = _ := congrArg (fun d : Chart.Axis →₀ ℕ => Finsupp.weight originalD5AmbientOrbitWeight d) he
    _ = _ := by
      simp only [map_add, Finsupp.weight_single, originalD5AmbientOrbitWeight, smul_eq_mul]
      omega

def originalD5UpperNormalizedLeadAddress (e : Chart.Axis →₀ ℕ) : ℕ × ℕ :=
  (Finsupp.weight originalD5AmbientOrbitWeight e, 2 * e Chart.Axis.u + e Chart.Axis.x)

theorem originalD5UpperNormalizedLeadAddress_injective_of_x_le_one
    (a b : Chart.Axis →₀ ℕ) (ha : a Chart.Axis.x ≤ 1) (hb : b Chart.Axis.x ≤ 1)
    (h : originalD5UpperNormalizedLeadAddress a = originalD5UpperNormalizedLeadAddress b) :
    a = b := by
  have hw := congrArg Prod.fst h
  have ht := congrArg Prod.snd h
  change Finsupp.weight originalD5AmbientOrbitWeight a = Finsupp.weight originalD5AmbientOrbitWeight b at hw
  change 2 * a Chart.Axis.u + a Chart.Axis.x = 2 * b Chart.Axis.u + b Chart.Axis.x at ht
  have hx : a Chart.Axis.x = b Chart.Axis.x := by
    have hm := congrArg (fun n : ℕ => n % 2) ht
    omega
  have hu : a Chart.Axis.u = b Chart.Axis.u := by omega
  have hz : a Chart.Axis.z = b Chart.Axis.z := by
    rw [originalD5AmbientOrbitWeight_read_axes a, originalD5AmbientOrbitWeight_read_axes b] at hw
    omega
  apply Finsupp.ext
  intro j
  cases j
  · exact hx
  · exact hu
  · exact hz

#print axioms originalD5AmbientOrbitWeight_read_axes
#print axioms originalD5UpperNormalizedLeadAddress_injective_of_x_le_one
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
