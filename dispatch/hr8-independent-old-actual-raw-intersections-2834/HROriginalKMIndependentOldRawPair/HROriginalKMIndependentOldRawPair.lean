import HROriginalKMOriginalRawAmbientGlue
import HROriginalKMOriginalRawAmbientPairAlignment
import HROriginalKMSpecSurjectionMono
import HROriginalKMPullbackMonoFactor

/-! The old original affine graph quotients meet over the independently
glued raw projective ambient in their literal original pair rings.
This construction does not refer to a six-chart scheme, its cover,
or any of its inverse maps. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas

open W4Universal HROriginalKMRawAllExactPullbacks
open HROriginalKMOriginalRawAmbientDescriptors HROriginalKMOriginalRawAmbientCycle
open HROriginalKMOriginalRawAmbientGlue HROriginalKMOriginalRawAmbientPairAlignment
open HROriginalKMSpecSurjectionMono HROriginalKMPullbackMonoFactor
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance independentOldRawAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance independentOldRawDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance independentOldRawCutRing (s : Bool) (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))

def independentOldRawFrame (a : OriginalPublishedFrameIndex) : RawOriginalProjectiveFrame := ⟨a.1, a.2⟩

def independentOldRawFrameInAmbient (a : OriginalPublishedFrameIndex) :
    originalRawFrameClosureSpec K a.1 a.2 ⟶ literalOriginalRawAmbient K :=
  originalRawFrameClosureInclusion K a.1 a.2 ≫ literalOriginalRawAmbientIncl K (independentOldRawFrame a)

private theorem independentOldRawCutInclusion_mono (a : OriginalPublishedFrameIndex) :
    Mono (originalRawFrameClosureInclusion K a.1 a.2) :=
  nativeSpec_surjection_mono
    (CommRingCat.ofHom (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K a.1 a.2))) Ideal.Quotient.mk_surjective

theorem independentOldRawFrameInAmbient_mono (a : OriginalPublishedFrameIndex) :
    Mono (independentOldRawFrameInAmbient K a) := by
  letI := independentOldRawCutInclusion_mono K a
  letI := literalOriginalRawAmbientIncl_open K (independentOldRawFrame a)
  unfold independentOldRawFrameInAmbient
  infer_instance

theorem independentOldRawPair_over_ambient (a b : OriginalPublishedFrameIndex) :
    IsPullback (originalPublishedRawPair_left K a.1 b.1 a.2 b.2)
      (originalPublishedRawPair_right K a.1 b.1 a.2 b.2)
      (independentOldRawFrameInAmbient K a) (independentOldRawFrameInAmbient K b) := by
  let x := independentOldRawFrame a
  let y := independentOldRawFrame b
  letI := independentOldRawCutInclusion_mono K b
  have hr := (originalRawGraphPair_right_ambient_pullback K a.1 b.1 a.2 b.2).w
  have hp : IsPullback (originalPublishedRawPair_left K a.1 b.1 a.2 b.2)
      (originalPublishedRawPair_right K a.1 b.1 a.2 b.2 ≫ originalRawFrameClosureInclusion K b.1 b.2)
      (independentOldRawFrameInAmbient K a) (literalOriginalRawAmbientIncl K y) := by
    rw [hr]
    exact (originalRawGraphPair_left_ambient_pullback K a.1 b.1 a.2 b.2).paste_vert
      (literalOriginalRawAmbientPairPullback K x y)
  exact pullback_of_mono_factor_snd hp

#print axioms independentOldRawFrameInAmbient_mono
#print axioms independentOldRawPair_over_ambient
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
