import HigherReconstruction.HRMarkedCFRealActualInternalFaceLimit31
import HigherReconstruction.HRMarkedCFRealActualNormalizedBoundaryBlock31
import HigherReconstruction.HRMarkedCFEntrywiseMatrixTopology31

/-! Whole actual ordered Type-(a) matrix converges to the same
regularized block matrix already used by the original Selected
face weight. Only local positive scales are considered. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 155000

abbrev CFRealActualNearAxis31 := CFRealActualAxes31 F (cfActualRealFaceLabels31 F) h

def cfRealActualNearRawMatrix31 (t : K × K) :
    Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K :=
  Matrix.of fun i j => cfRealActualNearRawRow31 F h x y
    (Sum.elim some (fun _ => none) j) (Sum.elim (fun _ => none) some j)
    ((cfRealActualAxes31 F (cfActualRealFaceLabels31 F) h) i).val t

theorem cfRealActualBoundaryMatrix_tendsto31 :
    letI : TopologicalSpace (Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K) :=
      cfEntrywiseMatrixTopology31 (CFRealActualNearAxis31 F h) K
    Filter.Tendsto (cfRealActualNearRawMatrix31 F h x y)
      (cfRealActualPositiveNormalFilter31 K)
      (𝓝 (cfRealActualNormalizedBoundaryRows31 F (cfActualRealFaceLabels31 F) h x y)) := by
  apply (cfEntrywiseMatrixTendsto31 _ _ _).mpr
  intro i c
  let j := Sum.elim some (fun _ => none) c
  let l := Sum.elim (fun _ => none) some c
  cases i with
  | inl i => exact cfRealActualInternalRawRow_tendsto31 F h x y j l i
  | inr i =>
    exact (cfRealActualExternalFace_continuous31 F h x y j l i).tendsto.mono_left nhdsWithin_le_nhds

#print axioms cfRealActualBoundaryMatrix_tendsto31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
