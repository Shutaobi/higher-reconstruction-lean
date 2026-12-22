import HROriginalKMPolynomialCoefficientPullback
import D5GeoKMUniversalOriginalWholeURawNormalization
import D5GeoKMUniversalOriginalWholeRawVPivotCover
import D5GeoKMUniversalOriginalRawUFrameOnPuCut

/-! The actual first-wire product ambient charts are native affine
pullbacks of the before-wire polynomials.  Each map is one of the
three manuscript coefficient projections (U, V, or U localized
at Pu), not an arbitrary normalized base. The graph kernel is a
separate closed restriction inside these very pullbacks. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMFirstWireProductNative

open W4Universal UniversalResidual HROriginalKMPolynomialCoefficientPullback
universe u
variable (K : Type u) [Field K]

local instance nativeFirstWireBeforeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance nativeFirstWireURing : CommRing (OriginalWholeUNormalizedAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUChart K)
local instance nativeFirstWireVRing : CommRing (ResidualAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldVChart K)
local instance nativeFirstWireBeforePuRing : CommRing (FirstUSixthWholeAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := firstUProductOriginalPu K)

theorem originalFirstUWireProduct_native :
    IsPullback (Spec.map (CommRingCat.ofHom (originalWholeUNormalizedMap K)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : OldUChart K →+* OriginalWholeUNormalizedAmbient K)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : FirstUProduct K →+* FirstOriginalReciprocalRawFour K)))
      (Spec.map (CommRingCat.ofHom (firstURawToChart K))) :=
  nativePolynomialCoefficient_pullback (Fin 4) (firstURawToChart K)

theorem originalFirstVWireProduct_native :
    IsPullback (Spec.map (CommRingCat.ofHom (firstVWholeRawFrameNormalizedMap K)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : OldVChart K →+* ResidualAmbient K)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : FirstUProduct K →+* FirstOriginalReciprocalRawFour K)))
      (Spec.map (CommRingCat.ofHom (firstVRawToOldV K))) :=
  nativePolynomialCoefficient_pullback (Fin 4) (firstVRawToOldV K)

theorem originalFirstUPuWireProduct_native :
    IsPullback (Spec.map (CommRingCat.ofHom (firstURawOnPuAmbientMap K)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : OldUPrincipal K →+* MvPolynomial (Fin 4) (OldUPrincipal K))))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : firstUProductOriginalPu K →+* FirstUSixthWholeAmbient K)))
      (Spec.map (CommRingCat.ofHom (firstUProductPuToSixth K))) :=
  nativePolynomialCoefficient_pullback (Fin 4) (firstUProductPuToSixth K)

#print axioms originalFirstUWireProduct_native
#print axioms originalFirstVWireProduct_native
#print axioms originalFirstUPuWireProduct_native

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMFirstWireProductNative
