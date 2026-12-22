import HigherReconstruction.HRMarkedCFEntrywiseMatrixTopology31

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
    letI : TopologicalSpace (Matrix J J K) := cfEntrywiseMatrixTopology31 J K
    Continuous (fun M : Matrix J J K => M.det) := by
  letI : TopologicalSpace (Matrix J J K) := cfEntrywiseMatrixTopology31 J K
  have eval (i j : J) : Continuous (fun M : Matrix J J K => M i j) := by
    change Continuous (fun M : J → J → K => M i j)
    exact (continuous_apply j).comp (continuous_apply i)
  have h : Continuous (fun M : Matrix J J K => ∑ σ : Equiv.Perm J,
      (Equiv.Perm.sign σ) • ∏ i : J, M (σ i) i) := by
    apply continuous_finset_sum
    intro σ _
    have hp : Continuous (fun M : Matrix J J K => ∏ i : J, M (σ i) i) :=
      continuous_finset_prod _ (fun i _ => eval (σ i) i)
    change Continuous (fun M : Matrix J J K => ((Equiv.Perm.sign σ : ℤ) • ∏ i : J, M (σ i) i))
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he
    · simpa [he] using hp
    · simpa [he] using hp.neg
  simpa only [Matrix.det_apply] using h

#print axioms cfOrderedAngleDet_continuous31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
