import HigherReconstruction.HRMarkedCFRealActualNearParentAir31
import HigherReconstruction.HRMarkedCFRealActualNearParentGround31
import HigherReconstruction.HRMarkedCFAffineDomain31

/-! Every actual selected clean real Type-(a) pair is approached by
genuine admissible parent configurations at all sufficiently small
positive normal scales, prior to the verified positive-affine
normalization. This is not a theorem about the topology of corners. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

def cfRealActualNearConfig31 (s : K) (hs : 0<s)
    (gaps : cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      x y (cfRealExactGroundMark31 F) s) : CFConfPlus31 K b m where
  air := fun i => cfRealNearParentPoint31 F h x y s (.inl i)
  real := fun j => (cfRealNearParentPoint31 F h x y s (.inr j)).1
  positive := cfRealNearParentAir_positive31 F h x y s hs
  distinct := cfRealNearParentAir_injective31 F h x y s hs gaps
  ordered := cfRealNearParentGround_increasing31 F h x y s hs gaps

theorem cfRealActualNearConfig_exists31 :
    ∃ δ : K, 0 < δ ∧ ∀ s, 0 < s → s < δ →
      ∃ U : CFConfPlus31 K b m,
        (∀ i, U.air i = cfRealNearParentPoint31 F h x y s (.inl i)) ∧
        (∀ j, U.real j = (cfRealNearParentPoint31 F h x y s (.inr j)).1) := by
  obtain ⟨δ,hδ,near⟩ := cfRealActualRawGaps_small31 (cfRealNearInner31 F h)
    (cfRealNearOuter31 F h) x y (cfRealExactGroundMark31 F)
  exact ⟨δ,hδ,fun s hs hd => ⟨cfRealActualNearConfig31 F h x y s hs (near s hs hd),
    fun _ => rfl,fun _ => rfl⟩⟩

#print axioms cfRealActualNearConfig31
#print axioms cfRealActualNearConfig_exists31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
