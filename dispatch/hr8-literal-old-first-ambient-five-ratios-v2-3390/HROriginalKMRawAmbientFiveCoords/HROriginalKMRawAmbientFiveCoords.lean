import HROriginalKMOriginalRawAmbientOverPolynomial
import D5GeoKMUniversalRawFirstProjectiveReciprocal

/-! Coordinates of the actual original before-wire ambient:
one first projective ratio and the four residual ratios, freely
polynomial over the exact original contraction polynomial ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveCoords
open HROriginalWireBase HROriginalKMRawOriginalBaseOverlap HROriginalKMOriginalRawAmbientOverPolynomial
universe u
variable (K : Type u) [Field K]

local instance publishedFiveBeforeAmbient : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

abbrev RawMarkedFive := MvPolynomial (Option (Fin 4)) (Raw K)

def firstRatioInPublishedRaw : FirstOriginalReciprocalRawFour K :=
  MvPolynomial.C (firstFullWireRatio K)

def markedFiveForward : RawMarkedFive K →+* FirstOriginalReciprocalRawFour K :=
  MvPolynomial.eval₂Hom (originalRawAmbientBaseRead K) (fun
    | none => firstRatioInPublishedRaw K
    | some j => MvPolynomial.X j)

theorem markedFiveForward_C (p : Raw K) :
    markedFiveForward K (MvPolynomial.C p) = originalRawAmbientBaseRead K p :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem markedFiveForward_first :
    markedFiveForward K (MvPolynomial.X none) = firstRatioInPublishedRaw K :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem markedFiveForward_residual (j : Fin 4) :
    markedFiveForward K (MvPolynomial.X (some j)) = MvPolynomial.X j :=
  MvPolynomial.eval₂Hom_X' _ _ _

def markedFiveReverseBase : OldUBase K →+* RawMarkedFive K :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp ((MvPolynomial.C : Coeff K →+* Raw K).comp (MvPolynomial.C : K →+* Coeff K)))
    (fun
      | .v => MvPolynomial.X none
      | .z => MvPolynomial.C (MvPolynomial.C (z K))
      | .root j => MvPolynomial.C (MvPolynomial.C (root K j)))

theorem markedFiveReverseBase_C (k : K) :
    markedFiveReverseBase K (MvPolynomial.C k) = MvPolynomial.C (MvPolynomial.C (MvPolynomial.C k)) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem markedFiveReverseBase_first :
    markedFiveReverseBase K (oldUV K) = MvPolynomial.X none :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem markedFiveReverseBase_Z :
    markedFiveReverseBase K (oldUZ K) = MvPolynomial.C (MvPolynomial.C (z K)) :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem markedFiveReverseBase_root (j : Fin 5) :
    markedFiveReverseBase K (oldURoot K j) = MvPolynomial.C (MvPolynomial.C (root K j)) :=
  MvPolynomial.eval₂Hom_X' _ _ _

def markedFiveReverseXY : FirstUProduct K →+* RawMarkedFive K :=
  MvPolynomial.eval₂Hom (markedFiveReverseBase K) (fun i => MvPolynomial.C (MvPolynomial.X i : Raw K))

theorem markedFiveReverseXY_C (a : OldUBase K) :
    markedFiveReverseXY K (MvPolynomial.C a) = markedFiveReverseBase K a :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem markedFiveReverseXY_X (i : Bool) :
    markedFiveReverseXY K (MvPolynomial.X i) = MvPolynomial.C (MvPolynomial.X i : Raw K) :=
  MvPolynomial.eval₂Hom_X' _ _ _

def markedFiveReverse : FirstOriginalReciprocalRawFour K →+* RawMarkedFive K :=
  MvPolynomial.eval₂Hom (markedFiveReverseXY K) (fun j => MvPolynomial.X (some j))

theorem markedFiveReverse_C (p : FirstUProduct K) :
    markedFiveReverse K (MvPolynomial.C p) = markedFiveReverseXY K p :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem markedFiveReverse_residual (j : Fin 4) :
    markedFiveReverse K (MvPolynomial.X j) = MvPolynomial.X (some j) :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem markedFiveReverse_first :
    markedFiveReverse K (firstRatioInPublishedRaw K) = MvPolynomial.X none := by
  rw [firstRatioInPublishedRaw, firstFullWireRatio, markedFiveReverse_C, markedFiveReverseXY_C,
    markedFiveReverseBase_first]

#print axioms markedFiveForward_C
#print axioms markedFiveForward_first
#print axioms markedFiveForward_residual
#print axioms markedFiveReverseBase_C
#print axioms markedFiveReverseBase_Z
#print axioms markedFiveReverseBase_root
#print axioms markedFiveReverse_first
#print axioms markedFiveReverse_residual
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveCoords
