import HigherReconstruction.D5GeoDiskFinite

/-! Expose the actual parameter ideal calculation already used
internally for noetherianity of the original formal disk.
The base is exactly K[[t]], not a polynomial replacement. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine
open GenericDoubleRoot PowerSeries
universe u
variable {K : Type u} [Field K]

theorem actualArcDisk_nonzero_ideal_power {I : Ideal (Base K)} (hI : I ≠ ⊥) :
    ∃ n : ℕ, I = Ideal.span {(X : Base K) ^ n} := by
  classical
  obtain ⟨a, ha, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have ex : ∃ n : ℕ, (X : Base K) ^ n ∈ I := ⟨_, power_mem ha hne⟩
  refine ⟨Nat.find ex, ?_⟩
  apply le_antisymm
  · intro b hb
    by_cases hz : b = 0
    · rw [hz]
      exact Ideal.zero_mem _
    apply Ideal.mem_span_singleton.mpr
    exact dvd_trans (pow_dvd_pow X (Nat.find_min' ex (power_mem hb hz))) X_pow_order_dvd
  · exact I.span_singleton_le_iff_mem.mpr (Nat.find_spec ex)

theorem actualArcDisk_parameter_residue :
    Ideal.span {(X : Base K)} = RingHom.ker (constantCoeff : Base K →+* K) := by
  ext a
  rw [Ideal.mem_span_singleton, RingHom.mem_ker, PowerSeries.X_dvd_iff]

theorem actualArcDisk_parameter_isMaximal : (Ideal.span {(X : Base K)}).IsMaximal := by
  rw [actualArcDisk_parameter_residue]
  apply RingHom.ker_isMaximal_of_surjective
  intro a
  exact ⟨PowerSeries.C a, by simp⟩

#print axioms actualArcDisk_nonzero_ideal_power
#print axioms actualArcDisk_parameter_isMaximal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine
