import HROriginalKMFirstVWireProductGraphClosed
import HROriginalKMNativeQuotientClosed

/-! All stalk maps of the literal V graph inclusion into the actual
first-wire product are surjective. This uses the already proved
same projection, without adding either the U or the Pu chart. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMFirstVWireProductGraphClosed

open W4Universal UniversalResidual HROriginalKMNativeQuotientClosed
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance firstVStalkBeforeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance firstVStalkProductRing : CommRing (ResidualAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldVChart K)
local instance firstVStalkDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance firstVStalkRawCutRing (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))

theorem originalVProduct_graph_stalk_surj (f : Fin 4 → Bool) (x : originalRawFrameClosureSpec K true f) :
    Function.Surjective ((originalVFrameToWireProduct K f).stalkMap x).hom :=
  nativeSpec_surjection_stalk _ _ (CommRingCat.ofHom (originalVFirstWireProduct_closedProjection K f))
    (originalVProductGraphProjection_surjective K f) x

#print axioms originalVProduct_graph_stalk_surj

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMFirstVWireProductGraphClosed
