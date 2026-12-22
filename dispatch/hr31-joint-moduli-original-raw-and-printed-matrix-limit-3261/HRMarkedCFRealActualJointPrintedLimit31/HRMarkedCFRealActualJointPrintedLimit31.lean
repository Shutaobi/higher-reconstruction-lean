import HigherReconstruction.HRMarkedCFRealActualJointMatrixLimit31
import HigherReconstruction.HRMarkedCFRealActualPositivePrintedMatrix31
import HigherReconstruction.HRMarkedCFRealActualNearGapTopology31

/-! Joint true original positive chart realization. There is a
neighborhood of the limiting factors on which all actual required
gaps hold, so the original printed CF near matrix realizes the
genuine raw matrix before its checked local boundary limit. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [OrderClosedTopology K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 165000

def cfRealActualJointPrinted31 (t : CFRealJointNormalInput31 (K:=K) F h) :
    Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K :=
  if hg : 0<t.2.1 ∧ cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      t.1.1 t.1.2 (cfRealExactGroundMark31 F) t.2.1
  then cfRealActualPositivePrintedMatrix31 F h t.1.1 t.1.2 t.2 hg.1 hg.2
  else 0

theorem cfRealActualJointPrinted_tendsto31 (x : (cfRealNearInner31 F h).X (K:=K))
    (y : (cfRealNearOuter31 F h).X (K:=K)) :
    letI : TopologicalSpace (Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K) :=
      cfEntrywiseMatrixTopology31 (CFRealActualNearAxis31 F h) K
    Filter.Tendsto (cfRealActualJointPrinted31 F h) (cfRealActualJointPositive31 F h x y)
      (𝓝 (cfRealActualNormalizedBoundaryRows31 F (cfActualRealFaceLabels31 F) h x y)) := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
  let w : CFRealJointNormalInput31 (K:=K) F h := ((x,y),(0,0))
  have g : ∀ᶠ t in cfRealActualJointPositive31 F h x y,
      cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
        t.1.1 t.1.2 (cfRealExactGroundMark31 F) t.2.1 :=
    (cfRealActualNearGaps_eventually31 F h x y).filter_mono nhdsWithin_le_nhds
  apply (cfRealActualJointRawMatrix_tendsto31 F h x y).congr'
  filter_upwards [g,self_mem_nhdsWithin (a := w)
    (s := {t : CFRealJointNormalInput31 (K:=K) F h | 0<t.2.1})] with t hg ht
  rw [cfRealActualJointPrinted31,dif_pos (show 0<t.2.1 ∧ _ from ⟨ht,hg⟩)]
  exact (cfRealActualPositivePrintedMatrix_raw31 F h t.1.1 t.1.2 t.2 ht hg).symm

#print axioms cfRealActualJointPrinted_tendsto31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
