import HigherReconstruction.HRMarkedCFActualArgContinuous31
import HigherReconstruction.HRMarkedCFInteriorLiteralNormalEdge31

/-! True continuity of the regularized original interior angle row
in the joint normal position and velocity. Continuity is asserted
only at an actual interior positive-height center, and equality off
the face uses the existing same-original-row specialization lemma. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open scoped Topology
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] {r : ℕ}
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 155000

theorem cfInteriorActualReflected_continuousAt31 (c dc p q dp dq : K × K) (hc : 0<c.2) :
    ContinuousAt (fun t : K × K => cfInteriorNormalReflected31 c dc p q dp dq t.1 t.2)
      ((0,0) : K × K) := by
  let P (t : K × K) := c+t.1 • q - bar (c+t.1 • p)
  let V (t : K × K) := cfInteriorNormalVelocity31 dc q dq t.1 t.2 -
    bar (cfInteriorNormalVelocity31 dc p dp t.1 t.2)
  have hf : Continuous (fun t : K × K => (P t,V t)) := by
    dsimp [P,V,cfInteriorNormalVelocity31,bar]
    fun_prop
  have hn : radius (P (0,0)) ≠ 0 := by
    simpa [P] using cfInteriorNormalReflected_face_noPole31 c hc
  exact ContinuousAt.comp (f := fun t : K × K => (P t,V t)) (x := ((0,0) : K × K))
    (cfActualDArg_continuousAt31 (P (0,0)) (V (0,0)) hn) hf.continuousAt

theorem cfInteriorActualRegularized_continuousAt31 (E : Edges r) (X v : Vertices r → K × K)
    (c dc : K × K) (e : Axes r) (hc : 0<c.2) :
    ContinuousAt (fun t : K × K => cfInteriorLiteralNormalRegularized31 E X v c dc t.1 t.2 e)
      ((0,0) : K × K) := by
  exact continuousAt_const.sub
    (cfInteriorActualReflected_continuousAt31 c dc (X (E.src e)) (X (E.dst e))
      (v (E.src e)) (v (E.dst e)) hc)

theorem cfInteriorActualNormal_tendsto_reg31 (E : Edges r) (X v : Vertices r → K × K)
    (c dc : K × K) (e : Axes r) (hc : 0<c.2) :
    Filter.Tendsto (fun t : K × K => cfInteriorLiteralNormalRegularized31 E X v c dc t.1 t.2 e)
      (𝓝 ((0,0) : K × K))
      (𝓝 (dArg (X (E.dst e)-X (E.src e)) (v (E.dst e)-v (E.src e)))) := by
  have h := cfInteriorActualRegularized_continuousAt31 E X v c dc e hc
  simpa only [ContinuousAt,cfInteriorLiteralNormal_tangentFace31] using h

#print axioms cfInteriorActualReflected_continuousAt31
#print axioms cfInteriorActualRegularized_continuousAt31
#print axioms cfInteriorActualNormal_tendsto_reg31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
