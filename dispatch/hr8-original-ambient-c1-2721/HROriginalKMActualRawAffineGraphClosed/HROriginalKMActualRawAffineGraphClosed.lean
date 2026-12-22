import HROriginalKMNativeQuotientClosed
import D5GeoKMUniversalOriginalRawFrameAffineClosureUniversal

/-! The actual full original before-wire affine graph has a closed
embedding and all stalk maps are surjective to its exact ambient.
This is the actual graph kernel quotient, not a separately chosen
or subsequently normalized closed model. -/
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMActualRawAffineGraphClosed

open W4Universal HROriginalKMNativeQuotientClosed
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance closedOriginalRawAmbient : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance closedOriginalRawDense : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance closedOriginalRawCut (s : Bool) (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))

theorem actualRawGraphInclusion_closed (s : Bool) (f : Fin 4 → Bool) :
    Topology.IsClosedEmbedding (originalRawFrameClosureInclusion K s f).base :=
  nativeSpec_surjection_closed _ _
    (CommRingCat.ofHom (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f)))
    Ideal.Quotient.mk_surjective

theorem actualRawGraphInclusion_stalk_surj (s : Bool) (f : Fin 4 → Bool) (x : originalRawFrameClosureSpec K s f) :
    Function.Surjective ((originalRawFrameClosureInclusion K s f).stalkMap x).hom :=
  nativeSpec_surjection_stalk _ _
    (CommRingCat.ofHom (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f)))
    Ideal.Quotient.mk_surjective x

#print axioms actualRawGraphInclusion_closed
#print axioms actualRawGraphInclusion_stalk_surj

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMActualRawAffineGraphClosed
