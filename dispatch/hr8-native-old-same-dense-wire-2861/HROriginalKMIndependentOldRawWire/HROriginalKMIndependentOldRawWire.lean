import HROriginalKMIndependentOldRawGlue
import HROriginalKMNativeGlueDescend

/-! The independent old graph scheme's contraction to the literal
wire Surface is independently glued from the original whole raw
coordinate rings and their exact two-leg scalar readings; it is
not defined by transporting the named six-chart projection. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas

open W4Universal UniversalResidual HROriginalKMRawAllExactPullbacks
open HROriginalKMMonoFamilyAtlas HROriginalKMNativeGlueDescend HROriginalKMPrincipalRingScheme
open HROriginalKMRawNativeSamePair HROriginalKMRawNativeMixedPair HROriginalKMRawGraphPrincipalOpens
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance independentOldWireBeforeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance independentOldWireDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance independentOldWireGraphCut (s : Bool) (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))

abbrev independentOldRawWireTarget : Scheme.{u} := Spec (CommRingCat.of (HROriginalWireBase.Surface K))

def independentOldRawChartWire (a : OriginalPublishedFrameIndex) :
    originalRawFrameClosureSpec K a.1 a.2 ⟶ independentOldRawWireTarget K :=
  exactSpecMap (originalWholeRawGraphSurfaceRead K a.1 a.2)

theorem independentOldRawPair_wire (a b : OriginalPublishedFrameIndex) :
    originalPublishedRawPair_left K a.1 b.1 a.2 b.2 ≫ independentOldRawChartWire K a =
      originalPublishedRawPair_right K a.1 b.1 a.2 b.2 ≫ independentOldRawChartWire K b := by
  rcases a with ⟨s, f⟩
  rcases b with ⟨t, g⟩
  let J := originalVFrameDiff f g
  let h := HROriginalKMRawVVExactPullback.originalFrameDiff_reverse_subset f g
  cases s <;> cases t
  · exact (rawSamePairSurface_left K false f J).trans (rawSamePairSurface_right K false f g J h).symm
  · exact (rawMixedPairSurface_left K false f J).trans (rawMixedPairSurface_right K false true f g J h).symm
  · exact (rawMixedPairSurface_left K true f J).trans (rawMixedPairSurface_right K true false f g J h).symm
  · exact (rawSamePairSurface_left K true f J).trans (rawSamePairSurface_right K true f g J h).symm

private theorem independentOldRawWire_glue (a b : (independentOldRawAtlas K).glueData.J) :
    (independentOldRawAtlas K).glueData.f a b ≫ independentOldRawChartWire K a.down =
      ((independentOldRawAtlas K).glueData.t a b ≫ (independentOldRawAtlas K).glueData.f b a) ≫
        independentOldRawChartWire K b.down := by
  change (independentOldRawAtlas K).left a b ≫ independentOldRawChartWire K a.down =
    ((independentOldRawAtlas K).swap a b ≫ (independentOldRawAtlas K).left b a) ≫ independentOldRawChartWire K b.down
  rw [(independentOldRawAtlas K).swap_left]
  exact independentOldRawPair_wire K a.down b.down

def independentOldRawWireProjection : independentOldRawScheme K ⟶ independentOldRawWireTarget K :=
  nativeGlueDescend (independentOldRawAtlas K).glueData (fun a => independentOldRawChartWire K a.down)
    (independentOldRawWire_glue K)

theorem independentOldRawWireProjection_reads (a : OriginalPublishedFrameIndex) :
    independentOldRawChartIncl K a ≫ independentOldRawWireProjection K = independentOldRawChartWire K a :=
  nativeGlueDescend_reads (independentOldRawAtlas K).glueData
    (fun a => independentOldRawChartWire K a.down) (independentOldRawWire_glue K) ⟨a⟩

#print axioms independentOldRawPair_wire
#print axioms independentOldRawWireProjection_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
