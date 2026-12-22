import HROriginalKMFirstUWireProductGraphClosed
import HROriginalKMNativeQuotientClosed

/-! All stalk maps of the literal U graph inclusion into the actual
first-wire product are surjective. This uses the already proved
same projection, without adding either the V or the Pu chart. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMFirstUWireProductGraphClosed

open W4Universal HROriginalKMNativeQuotientClosed
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance firstUStalkBeforeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance firstUStalkProductRing : CommRing (OriginalWholeUNormalizedAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUChart K)
local instance firstUStalkDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance firstUStalkRawCutRing (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))

theorem originalUProduct_graph_stalk_surj (f : Fin 4 → Bool) (x : originalRawFrameClosureSpec K false f) :
    Function.Surjective ((originalUFrameToWireProduct K f).stalkMap x).hom :=
  nativeSpec_surjection_stalk _ _ (CommRingCat.ofHom (originalUFirstWireProduct_closedProjection K f))
    (originalUProductGraphProjection_surjective K f) x

#print axioms originalUProduct_graph_stalk_surj

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMFirstUWireProductGraphClosed
