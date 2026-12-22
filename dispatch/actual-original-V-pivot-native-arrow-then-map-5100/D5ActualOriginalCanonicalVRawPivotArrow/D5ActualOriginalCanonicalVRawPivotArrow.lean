import D5ActualOriginalCanonicalVFrameChartLift
import D5ActualOriginalCanonicalVRawPivotRead
import HROriginalKMRawVNativeLanding

/-! Use the physically installed original quotient rings for the
canonical native V-pivot arrow to its whole old raw frame. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalKMPrincipalRingScheme HROriginalKMRawVNativeLanding
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameCover
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance actualCanonicalRawAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance actualCanonicalRawOldDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance actualCanonicalRawRing (s : Bool) (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))

def actualCanonicalVRawPivotArrow (r : Fin 5) :
    Spec (CommRingCat.of (EAt K r)) ⟶ originalRawFrameClosureSpec K true (actualOriginalVFrameOfPivot r) :=
  exactSpecMap (actualCanonicalVRawPivotRead K r)

private theorem composeTwoExactSpecs {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (m : S →+* T) (n : R →+* S) :
    exactSpecMap (m.comp n) = exactSpecMap m ≫ exactSpecMap n := by
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem actualCanonicalVRawPivotMap_via_normalized (r : Fin 5) :
    actualCanonicalVRawPivotArrow K r =
      actualCanonicalVFrameChartLift K r ≫ originalVFramePatchIncl K (actualOriginalVFrameOfPivot r) r ≫
        (originalRawVNormalizedSpecIso K (actualOriginalVFrameOfPivot r)).inv := by
  let f := actualOriginalVFrameOfPivot r
  let e : OriginalRawFrameClosureRing K true f →+* ActualOriginalVFrameCut K f :=
    (originalWholeRawVNormalizedEquiv K f).toRingHom
  let m : ActualOriginalVFramePivotOpen K f r →+* EAt K r := (actualCanonicalVSwitchCollapse K r).comp
    (actualOriginalVFramePivotTransition K f r).toRingHom
  let n := actualOriginalVFramePivotOpenRead K f r
  calc
    _ = exactSpecMap ((m.comp n).comp e) := rfl
    _ = exactSpecMap (m.comp n) ≫ exactSpecMap e := composeTwoExactSpecs (m.comp n) e
    _ = (exactSpecMap m ≫ exactSpecMap n) ≫ exactSpecMap e :=
      congrArg (· ≫ exactSpecMap e) (composeTwoExactSpecs m n)
    _ = _ := Category.assoc _ _ _

#print axioms actualCanonicalVRawPivotMap_via_normalized
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
end
