import HigherReconstruction.HRMarkedCFArgActualSlopeLimit31
import HigherReconstruction.HRMarkedCFOriginalNoPole31

/-! The literal CF form on the whole open graph, before substitution
of any boundary density, has the checked actual edge first jet as
its real-line directional derivative. Both direct and reflected
arguments use their own genuine nonvanishing radii. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Topology
universe z
variable {K : Type z} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
  [T1Space K] {b m : ℕ}
set_option maxHeartbeats 1450000

theorem cfOriginalEdgeActualSlope_tendsto31 (x v h : Chart K b m) (i : Fin (b+1)) (j : Vertex b m)
    (hd : radius (point x j - aerial x i) ≠ 0)
    (hb : radius (point x j - bar (aerial x i)) ≠ 0) :
    Filter.Tendsto (fun t : K => (form (x+t • v) h i j - form x h i j)/t)
      (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (cfOriginalEdgeFirstJet31 x v h i j)) := by
  let A := point x j - aerial x i
  let B := point x j - bar (aerial x i)
  let va := tangent v j - speed v i
  let vb := tangent v j - bar (speed v i)
  let ha := tangent h j - speed h i
  let hb' := tangent h j - bar (speed h i)
  have e : (fun t : K => (form (x+t • v) h i j - form x h i j)/t) =
      (fun t : K => (dArg (A+t • va) ha-dArg A ha)/t -
        (dArg (B+t • vb) hb'-dArg B hb')/t) := by
    funext t
    unfold form
    rw [cfOriginalDirectVector_move31,cfOriginalReflectedVector_move31]
    change (dArg (A+t • va) ha-dArg (B+t • vb) hb'-(dArg A ha-dArg B hb'))/t =
      (dArg (A+t • va) ha-dArg A ha)/t-(dArg (B+t • vb) hb'-dArg B hb')/t
    rw [← sub_div]
    congr 1
    ring
  rw [e]
  exact (cfArgActualSlope_tendsto31 A va ha hd).sub (cfArgActualSlope_tendsto31 B vb hb' hb)

variable [LinearOrder K] [IsStrictOrderedRing K]
theorem cfOriginalOpenEdgeActualSlope_tendsto31 (x : OpenChart K b m) (v h : Chart K b m)
    (i : Fin (b+1)) (j : Vertex b m) (hj : j ≠ .inl i) :
    Filter.Tendsto (fun t : K => (form (x.val+t • v) h i j - form x.val h i j)/t)
      (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (cfOriginalEdgeFirstJet31 x.val v h i j)) :=
  cfOriginalEdgeActualSlope_tendsto31 x.val v h i j
    (cfOriginalDirectRadius_ne31 x i j hj) (cfOriginalReflectedRadius_ne31 x i j)

#print axioms cfOriginalEdgeActualSlope_tendsto31
#print axioms cfOriginalOpenEdgeActualSlope_tendsto31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
