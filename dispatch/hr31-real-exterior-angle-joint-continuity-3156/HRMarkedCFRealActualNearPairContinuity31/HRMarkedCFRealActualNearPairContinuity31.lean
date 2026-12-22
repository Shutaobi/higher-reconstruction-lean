import HigherReconstruction.HRMarkedCFActualArgContinuous31
import HigherReconstruction.HRMarkedCFRealActualNearOriginalPairs31

/-! Actual labeled real-face point and direction functions are jointly
continuous in normal position and speed. The original label tag is
fixed while the affine factors are evaluated. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [TopologicalSpace K] [IsTopologicalRing K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 145000

theorem cfRealActualNearPair_continuous31 (j : Option (cfRealNearInner31 F h).Axis)
    (l : Option (cfRealNearOuter31 F h).Axis) (v : Vertex b m) :
    Continuous (fun t : K × K => cfRealNearDirectionPair31 F h x y t.1 t.2 j l v) := by
  cases e : cfRealInsertionTag31 F (cfActualRealFaceLabels31 F) v with
  | inl i =>
    simp only [cfRealNearDirectionPair31,cfRealInsertPair31,e,Sum.elim_inl]
    unfold cfRealApplyAffinePair31 cfAffinePoint31 cfAffineVelocity31
    fun_prop
  | inr i =>
    simp only [cfRealNearDirectionPair31,cfRealInsertPair31,e,Sum.elim_inr]
    exact continuous_const

#print axioms cfRealActualNearPair_continuous31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
