import HigherReconstruction.HRMarkedCFActualFactorChartTopologyRead31
import HigherReconstruction.HRMarkedCFRealActualCollarInverseCoordinatesContinuous31
import HigherReconstruction.HRMarkedCFRealActualPositiveCollarContinuous31
import HigherReconstruction.HRMarkedCFRealActualPositiveCollarRangeRead31

/-! The literal positive real-face collar is a homeomorphism onto
its actual raw-coordinate image. The inverse uses only the actual
normal and the two same-factor coordinate reads. No assertion that
this image is a complete compactification face or an integration
domain is contained in this result. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [TopologicalSpace K] [IsTopologicalRing K]
  [ContinuousInv₀ K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000

theorem cfRealNearActualParentRangeInv_continuous31 :
    letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
    letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
    Continuous (cfRealNearActualParentRangeEquiv31 (K:=K) F h).symm := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
  let S := ↥(CFRealActualPositiveCollarRange31 (K:=K) F h)
  let f := (cfRealNearActualParentRangeEquiv31 (K:=K) F h).symm
  let P (p : S) := p.val
  have hP : Continuous P := continuous_subtype_val
  have hs := ((cfRealNearCenterScale_continuous31 F h).comp hP).snd
  have escale (p : S) : (cfRealNearCenterScale31 F h (P p)).2 = (f p).2.val :=
    congrArg (fun z : K × K => z.2) (cfRealNearActualParentRangeEquiv_scale31 F h p)
  have hn (p : S) : (cfRealNearCenterScale31 F h (P p)).2 ≠ 0 := by
    rw [escale]
    exact ne_of_gt (f p).2.property
  have hscale : Continuous (fun p : S => (f p).2.val) := by
    rw [← funext escale]
    exact hs
  have hS : Continuous (fun p : S => (f p).2) := hscale.subtype_mk _
  have hI : Continuous (fun p : S => (f p).1.1) := by
    apply cfRealActualFactor_continuousFromPoints31
    intro v
    have e : (fun p : S =>
        cfAffinePointNormalize31 (cfRealNearCenterScale31 F h (P p)).1
          (cfRealNearCenterScale31 F h (P p)).2 (P p (cfRealNearInnerOriginalVertex31 F v))) =
          (fun p : S => cfRealFactorPoint31 (cfRealNearInner31 F h) (f p).1.1 v) :=
      funext fun p => cfRealNearActualParentRangeEquiv_inside31 F h p v
    rw [← e]
    exact cfRealNearInnerReadFromParent_continuous31 F h P hP hn v
  have hO : Continuous (fun p : S => (f p).1.2) := by
    apply cfRealActualFactor_continuousFromPoints31
    intro v
    have e : (fun p : S => cfRealNearOuterReadPoint31 F
        (cfRealNearCenterScale31 F h (P p)).1 (P p) v) =
          (fun p : S => cfRealFactorPoint31 (cfRealNearOuter31 F h) (f p).1.2 v) :=
      funext fun p => cfRealNearActualParentRangeEquiv_outside31 F h p v
    rw [← e]
    exact cfRealNearOuterReadFromParent_continuous31 F h P hP v
  show Continuous f
  exact (hI.prodMk hO).prodMk hS

def cfRealNearActualParentHomeomorph31 :
    letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
    letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
    CFRealActualPositiveCollarData31 (K:=K) F h ≃ₜ
      ↥(CFRealActualPositiveCollarRange31 (K:=K) F h) := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
  refine ⟨cfRealNearActualParentRangeEquiv31 F h,?_,cfRealNearActualParentRangeInv_continuous31 F h⟩
  have hf : Continuous (fun p : CFRealActualPositiveCollarData31 (K:=K) F h =>
      (cfRealNearActualParentRangeEquiv31 F h p).val) := by
    simpa only [cfRealNearActualParentRangeEquiv_fwd31] using
      (cfRealNearActualParentMap_continuous31 (K:=K) F h)
  exact hf.subtype_mk _

#print axioms cfRealNearActualParentRangeInv_continuous31
#print axioms cfRealNearActualParentHomeomorph31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
