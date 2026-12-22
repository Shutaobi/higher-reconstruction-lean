import HigherReconstruction.HRMarkedCFOrderedAngleDetContinuous31
import HigherReconstruction.HRMarkedCFRealActualPrintedBoundaryLimit31

/-! The genuine ordered pullback of the original printed angle
determinant tends to the product of the two actual normalized factor
densities (before boundary orientation and normalization). This is
not the integral or volume comparison theorem. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 155000

theorem cfRealActualPulledDensity_tendsto31 (δ : K)
    (near : ∀ s, 0<s → s<δ → cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      x y (cfRealExactGroundMark31 F) s) :
    Filter.Tendsto (fun t => (cfRealActualPrintedWithin31 F h x y δ near t).det)
      (𝓝[{t : K × K | 0<t.1 ∧ t.1<δ}] ((0,0):K × K))
      (𝓝 ((cfRealNearInner31 F h).density x * (cfRealNearOuter31 F h).density y)) := by
  letI : TopologicalSpace (Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K) :=
    cfEntrywiseMatrixTopology31 (CFRealActualNearAxis31 F h) K
  let M := cfRealActualNormalizedBoundaryRows31 F (cfActualRealFaceLabels31 F) h x y
  have hc := (cfOrderedAngleDet_continuous31 (K:=K) (J:=CFRealActualNearAxis31 F h)).tendsto M
  have hf := hc.comp (cfRealActualPrintedWithin_tendsto31 F h x y δ near)
  have hdet : M.det = (cfRealNearInner31 F h).density x * (cfRealNearOuter31 F h).density y := by
    simp only [M,cfRealActualNormalizedBoundaryBlock31, Matrix.det_fromBlocks_zero₁₂,Factor.density]
  simpa only [Function.comp_apply,hdet] using hf

#print axioms cfRealActualPulledDensity_tendsto31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
