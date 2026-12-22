import HigherReconstruction.HRMarkedCFInteriorActualNormalContinuity31

/-! The *original* Type-(b) row, before regularization, has the same
limit when approaching with nonzero normal position. This is eventual
equality of the same original form and its verified extension, not
agreement only of their two unrelated values at the boundary. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open scoped Topology
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] {r : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 145000

theorem cfInteriorActualOriginal_tendsto31 (E : Edges r) (X v : Vertices r → K × K)
    (c dc : K × K) (e : Axes r) (hc : 0<c.2) :
    Filter.Tendsto (fun t : K × K => cfInteriorLiteralNormalFull31 E X v c dc t.1 t.2 e)
      (𝓝[{t : K × K | t.1 ≠ 0}] ((0,0) : K × K))
      (𝓝 (dArg (X (E.dst e)-X (E.src e)) (v (E.dst e)-v (E.src e)))) := by
  have h := (cfInteriorActualNormal_tendsto_reg31 E X v c dc e hc).mono_left
    (nhdsWithin_le_nhds (s := {t : K × K | t.1 ≠ 0}))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (a := ((0,0) : K × K)) (s := {t : K × K | t.1 ≠ 0})] with t ht
  exact (cfInteriorLiteralNormal_offFace31 E X v c dc t.1 t.2 e ht).symm

#print axioms cfInteriorActualOriginal_tendsto31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
