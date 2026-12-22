import HigherReconstruction.HRMarkedCFOriginalEdgeJet31
import Mathlib.Topology.Algebra.Field
import Mathlib.Tactic.FunProp

/-! The exact rational original angle form, with genuine continuity
where the original denominator is nonzero. The field topology is
explicit; nothing is inferred from Lean's division-by-zero value. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Topology
universe z
variable {K : Type z} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 145000

theorem cfActualDArg_continuousAt31 (p v : K × K) (h : radius p ≠ 0) :
    ContinuousAt (fun w : (K × K) × (K × K) => dArg w.1 w.2) (p,v) := by
  have hn : Continuous (fun w : (K × K) × (K × K) => w.1.1*w.2.2-w.1.2*w.2.1) := by
    fun_prop
  have hd : Continuous (fun w : (K × K) × (K × K) => radius w.1) := by
    unfold radius
    fun_prop
  exact hn.continuousAt.div hd.continuousAt h

#print axioms cfActualDArg_continuousAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
