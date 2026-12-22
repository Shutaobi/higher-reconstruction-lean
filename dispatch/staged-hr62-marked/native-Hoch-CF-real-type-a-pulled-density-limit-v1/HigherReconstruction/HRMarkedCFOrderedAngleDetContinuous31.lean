import HigherReconstruction.HRMarkedCFActualArgContinuous31

/-! Continuity of the finite angle-row determinant using its actual
signed polynomial formula. No differential-form or volume theorem
is used on a matrix that is just an ordered tangent read. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Topology Classical
universe z u
variable {K : Type z} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
variable {J : Type u} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

theorem cfOrderedAngleDet_continuous31 :
    Continuous (fun M : Matrix J J K => M.det) := by
  simp only [Matrix.det_apply]
  apply continuous_finset_sum
  intro σ _
  have hp : Continuous (fun M : Matrix J J K => ∏ i : J, M (σ i) i) :=
    continuous_finset_prod _ (fun i _ => (continuous_apply i).comp (continuous_apply (σ i)))
  change Continuous (fun M : Matrix J J K => ((Equiv.Perm.sign σ : ℤ) • ∏ i : J, M (σ i) i))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he
  · simpa [he] using hp
  · simpa [he] using hp.neg

#print axioms cfOrderedAngleDet_continuous31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
