import D5GeoKMUniversalOriginalWholeURawNormalization
import D5GeoKMUniversalOriginalRawUFramePuRestriction

/-! D(Pu) on the original smaller U first-wire product really is
the smaller Pu product, with the same original four residual affine
coordinates. The pre-cut and first-wire quotient projections form
the literal square on the OldUChart coefficient and each slot. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

local instance originalUProductPuRawRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance originalUProductPuNormRing : CommRing (OriginalWholeUNormalizedAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUChart K)
local instance originalUProductPuCoeffRing : CommRing (MvPolynomial (Fin 4) (OldUPrincipal K)) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUPrincipal K)

def originalUFirstWireProductPuMark : OriginalWholeUNormalizedAmbient K :=
  MvPolynomial.C (oldUCoeff K (oldUPu K))

abbrev OriginalUFirstWireProductPuOpen := Localization.Away (originalUFirstWireProductPuMark K)

def originalUFirstWireProductPuOpenRead :
    OriginalWholeUNormalizedAmbient K →+* OriginalUFirstWireProductPuOpen K :=
  algebraMap _ _

def originalUFirstWireProductPuMap : OriginalWholeUNormalizedAmbient K →+* MvPolynomial (Fin 4) (OldUPrincipal K) :=
  MvPolynomial.map (oldUPrincipalRead K)

def originalUFirstWireProductPuEquiv :
    OriginalUFirstWireProductPuOpen K ≃+* MvPolynomial (Fin 4) (OldUPrincipal K) := by
  letI : IsLocalization.Away (oldUCoeff K (oldUPu K)) (OldUPrincipal K) :=
    inferInstanceAs (IsLocalization.Away (oldUCoeff K (oldUPu K)) (Localization.Away (oldUCoeff K (oldUPu K))))
  exact RawAmbientCoeffAway.equiv (S := OldUPrincipal K) (Fin 4) (oldUCoeff K (oldUPu K))

theorem originalUFirstWireProductPuEquiv_read (a : OriginalWholeUNormalizedAmbient K) :
    originalUFirstWireProductPuEquiv K (originalUFirstWireProductPuOpenRead K a) = originalUFirstWireProductPuMap K a := by
  letI : IsLocalization.Away (oldUCoeff K (oldUPu K)) (OldUPrincipal K) :=
    inferInstanceAs (IsLocalization.Away (oldUCoeff K (oldUPu K)) (Localization.Away (oldUCoeff K (oldUPu K))))
  exact RawAmbientCoeffAway.equiv_read (S := OldUPrincipal K) (Fin 4) (oldUCoeff K (oldUPu K)) a

private theorem originalUFirstWireProductPuCoefficient_read (a : FirstUProduct K) :
    firstUProductPuToSixth K (algebraMap (FirstUProduct K) (firstUProductOriginalPu K) a) =
      oldUPrincipalRead K (firstURawToChart K a) := by
  unfold firstUProductPuToSixth
  apply IsLocalization.Away.lift_eq

theorem originalUFirstWireProductPu_projection_square :
    (firstURawOnPuAmbientMap K).comp (firstURawWholePuMap K) =
      (originalUFirstWireProductPuMap K).comp (originalWholeUNormalizedMap K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change MvPolynomial.map (firstUProductPuToSixth K)
      (MvPolynomial.map (algebraMap (FirstUProduct K) (firstUProductOriginalPu K)) (MvPolynomial.C a)) =
      MvPolynomial.map (oldUPrincipalRead K) (MvPolynomial.map (firstURawToChart K) (MvPolynomial.C a))
    simp only [MvPolynomial.map_C]
    exact congrArg MvPolynomial.C (originalUFirstWireProductPuCoefficient_read K a)
  · intro j
    change MvPolynomial.map (firstUProductPuToSixth K)
      (MvPolynomial.map (algebraMap (FirstUProduct K) (firstUProductOriginalPu K)) (MvPolynomial.X j)) =
      MvPolynomial.map (oldUPrincipalRead K) (MvPolynomial.map (firstURawToChart K) (MvPolynomial.X j))
    simp only [MvPolynomial.map_X]

#print axioms originalUFirstWireProductPuEquiv_read
#print axioms originalUFirstWireProductPu_projection_square

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
