import HigherReconstruction.HRMarkedCFRealActualPrintedBoundaryLimit31
import HigherReconstruction.HRMarkedCFPositiveNormalNontrivial31

/-! The boundary matrix is forced by actual positive-scale printed
rows and honest continuity at the boundary; it need not be required
as an extra identification of the compactified chart. Nontriviality
of the genuine small positive normal filter is checked explicitly. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
  [OrderTopology K] [DenselyOrdered K] [NoMinOrder K] [T2Space K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 155000

theorem cfRealActualCompactRead_unique31 (δ : K) (hδ : 0<δ)
    (near : ∀ s, 0<s → s<δ → cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      x y (cfRealExactGroundMark31 F) s)
    (M : (K × K) → Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K)
    (hM : letI : TopologicalSpace (Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K) :=
        cfEntrywiseMatrixTopology31 (CFRealActualNearAxis31 F h) K
      ContinuousAt M ((0,0) : K × K))
    (same : ∀ t : K × K, ∀ (ht : 0<t.1) (hsmall : t.1<δ),
      M t = cfRealActualPositivePrintedMatrix31 F h x y t ht (near t.1 ht hsmall)) :
    M (0,0) = cfRealActualNormalizedBoundaryRows31 F (cfActualRealFaceLabels31 F) h x y := by
  letI : TopologicalSpace (Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K) :=
    cfEntrywiseMatrixTopology31 (CFRealActualNearAxis31 F h) K
  let L : Filter (K × K) := 𝓝[{t : K × K | 0<t.1 ∧ t.1<δ}] ((0,0):K × K)
  letI : L.NeBot := cfActualPositiveNormal_neBot31 δ hδ
  have hC : ContinuousAt M ((0,0):K × K) := hM
  have hf : Filter.Tendsto M L (𝓝 (M (0,0))) := hC.tendsto.mono_left nhdsWithin_le_nhds
  have hg : Filter.Tendsto M L (𝓝 (cfRealActualNormalizedBoundaryRows31 F
      (cfActualRealFaceLabels31 F) h x y)) := by
    apply (cfRealActualPrintedWithin_tendsto31 F h x y δ near).congr'
    filter_upwards [self_mem_nhdsWithin (a := ((0,0):K × K)) (s := {t : K × K | 0<t.1 ∧ t.1<δ})] with t ht
    rw [cfRealActualPrintedWithin31,dif_pos ht]
    exact (same t ht.1 ht.2).symm
  apply Matrix.ext
  intro i j
  exact tendsto_nhds_unique ((cfEntrywiseMatrixTendsto31 _ _ _).mp hf i j)
    ((cfEntrywiseMatrixTendsto31 _ _ _).mp hg i j)

#print axioms cfRealActualCompactRead_unique31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
