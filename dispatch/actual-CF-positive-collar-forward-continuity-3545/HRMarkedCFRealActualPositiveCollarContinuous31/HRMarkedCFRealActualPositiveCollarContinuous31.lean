import HigherReconstruction.HRMarkedCFRealActualPositiveCollarFaithful31
import HigherReconstruction.HRMarkedCFRealActualNearChartJointTopology31

/-! The actual positive input (with its fixed actual factor spaces)
has the continuous forward map to the original parent vertices.
This is the original joint pair on (s,0), read at its point arm. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [TopologicalSpace K] [IsTopologicalRing K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1400000

theorem cfRealNearActualParentMap_continuous31 :
    letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
    letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
    Continuous (cfRealNearActualParentMap31 (K:=K) F h) := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
  let D := CFRealActualPositiveCollarData31 (K:=K) F h
  let J := CFRealJointNormalInput31 (K:=K) F h
  let f (p : D) : J := (p.1,(p.2.val,0))
  have hs : Continuous (fun p : D => p.2.val) := continuous_subtype_val.comp continuous_snd
  have hf : Continuous f := continuous_fst.prodMk (hs.prodMk continuous_const)
  apply continuous_pi
  intro v
  have hp := ((cfRealNearDirectionPair_joint_continuous31 (K:=K) F h none none v).comp hf).fst
  have he : (fun p : D =>
      (cfRealNearDirectionPair31 F h (f p).1.1 (f p).1.2 (f p).2.1 (f p).2.2 none none v).1) =
      (fun p : D => cfRealNearActualParentMap31 F h p v) :=
    funext fun p => cfRealNearDirectionPair_point31 F h p.1.1 p.1.2 p.2.val 0 none none v
  rw [← he]
  exact hp

#print axioms cfRealNearActualParentMap_continuous31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
