import HigherReconstruction.HRMarkedCFRealActualPositivePrintedMatrix31

/-! Limit of the original printed CF near matrix on the actual
admissible chart points at all sufficiently small positive scales.
Changes of values outside that neighborhood play no role. -/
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

def cfRealActualPrintedWithin31 (δ : K)
    (near : ∀ s, 0<s → s<δ → cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      x y (cfRealExactGroundMark31 F) s) (t : K × K) :
    Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K :=
  if ht : 0<t.1 ∧ t.1<δ then cfRealActualPositivePrintedMatrix31 F h x y t ht.1 (near t.1 ht.1 ht.2)
  else 0

theorem cfRealActualPrintedWithin_tendsto31 (δ : K)
    (near : ∀ s, 0<s → s<δ → cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      x y (cfRealExactGroundMark31 F) s) :
    letI : TopologicalSpace (Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K) :=
      cfEntrywiseMatrixTopology31 (CFRealActualNearAxis31 F h) K
    Filter.Tendsto (cfRealActualPrintedWithin31 F h x y δ near)
      (𝓝[{t : K × K | 0<t.1 ∧ t.1<δ}] ((0,0):K × K))
      (𝓝 (cfRealActualNormalizedBoundaryRows31 F (cfActualRealFaceLabels31 F) h x y)) := by
  have hm : (𝓝[{t : K × K | 0<t.1 ∧ t.1<δ}] ((0,0):K × K)) ≤
      cfRealActualPositiveNormalFilter31 K :=
    nhdsWithin_mono _ (fun _ ht => ht.1)
  have hr := (cfRealActualBoundaryMatrix_tendsto31 F h x y).mono_left hm
  apply hr.congr'
  filter_upwards [self_mem_nhdsWithin (a := ((0,0):K × K)) (s := {t : K × K | 0<t.1 ∧ t.1<δ})] with t ht
  rw [cfRealActualPrintedWithin31,dif_pos ht]
  exact (cfRealActualPositivePrintedMatrix_raw31 F h x y t ht.1 (near t.1 ht.1 ht.2)).symm

#print axioms cfRealActualPrintedWithin_tendsto31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
