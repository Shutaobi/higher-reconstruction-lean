import HigherReconstruction.HRMarkedCFActualArgContinuous31

/-! Put the ordinary entrywise product topology on the same Matrix,
not an enlarged/coarser object. Name it so that the raw chart limit,
printed chart limit and finite determinant use the identical instance. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Topology
universe z u v
variable {K : Type z} [TopologicalSpace K] {J : Type u} {X : Type v}
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 140000

def cfEntrywiseMatrixTopology31 (J : Type u) (K : Type z) [TopologicalSpace K] :
    TopologicalSpace (Matrix J J K) := inferInstanceAs (TopologicalSpace (J → J → K))

theorem cfEntrywiseMatrixTendsto31 (M : X → Matrix J J K) (P : Matrix J J K) (L : Filter X) :
    letI : TopologicalSpace (Matrix J J K) := cfEntrywiseMatrixTopology31 J K
    Filter.Tendsto M L (𝓝 P) ↔ ∀ i j, Filter.Tendsto (fun x => M x i j) L (𝓝 (P i j)) := by
  change Filter.Tendsto (fun (x : X) (i j : J) => M x i j) L (𝓝 (fun i j => P i j)) ↔ _
  simp only [tendsto_pi_nhds]

#print axioms cfEntrywiseMatrixTendsto31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
