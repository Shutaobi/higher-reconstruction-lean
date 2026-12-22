import HigherReconstruction.HRMarkedCFRealActualExternalFaceContinuity31

/-! The actual inner parent row is constant in the positive scaling
variable after exact cancellation, hence tends to its own verified
original regularization. This is a limit of the same row off the face. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [TopologicalSpace K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 155000

def cfRealActualPositiveNormalFilter31 (K : Type z) [Field K] [LinearOrder K] [TopologicalSpace K] :
    Filter (K × K) := 𝓝[{t : K × K | 0 < t.1}] ((0,0) : K × K)

omit [TopologicalSpace K] in
theorem cfRealActualInternalRawRow_eq31 (j : Option (cfRealNearInner31 F h).Axis)
    (l : Option (cfRealNearOuter31 F h).Axis) (e : (cfRealNearInner31 F h).Axis) (t : K × K)
    (ht : 0<t.1) :
    cfRealActualNearRawRow31 F h x y j l
      ((cfRealActualAxes31 F (cfActualRealFaceLabels31 F) h) (.inl e)).val t =
      cfRealActualInnerRegularized31 F (cfActualRealFaceLabels31 F) h x e j :=
  cfRealActualInner_fromParent31 F (cfActualRealFaceLabels31 F) h x y e j l _ t.1 _ t.2 (ne_of_gt ht)

theorem cfRealActualInternalRawRow_tendsto31 (j : Option (cfRealNearInner31 F h).Axis)
    (l : Option (cfRealNearOuter31 F h).Axis) (e : (cfRealNearInner31 F h).Axis) :
    Filter.Tendsto (cfRealActualNearRawRow31 F h x y j l
      ((cfRealActualAxes31 F (cfActualRealFaceLabels31 F) h) (.inl e)).val)
      (cfRealActualPositiveNormalFilter31 K)
      (𝓝 (cfRealActualInnerRegularized31 F (cfActualRealFaceLabels31 F) h x e j)) := by
  have hc : Filter.Tendsto (fun _ : K × K => cfRealActualInnerRegularized31 F
          (cfActualRealFaceLabels31 F) h x e j)
      (cfRealActualPositiveNormalFilter31 K)
      (𝓝 (cfRealActualInnerRegularized31 F (cfActualRealFaceLabels31 F) h x e j)) := tendsto_const_nhds
  apply hc.congr'
  rw [cfRealActualPositiveNormalFilter31]
  filter_upwards [self_mem_nhdsWithin (a := ((0,0):K × K)) (s := {t : K × K | 0<t.1})] with t ht
  exact (cfRealActualInternalRawRow_eq31 F h x y j l e t ht).symm

#print axioms cfRealActualInternalRawRow_eq31
#print axioms cfRealActualInternalRawRow_tendsto31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
