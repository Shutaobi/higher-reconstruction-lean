import D5ActualOrdinaryReciprocalLineScheme

/-! The ordinary reciprocal overlap has the exact same coordinate
and reciprocal maps as the native marked projective-line presentation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMPrincipalRingScheme
universe u
variable (R : Type u) [CommRing R]

def nativeOrdinaryMarkedAffineIso : lineAffine R ≅ Spec (CommRingCat.of (Polynomial R)) :=
  exactSpecRingEquiv (nativeOrdinaryLinePolynomialEquiv R)

def nativeOrdinaryMarkedCommonIso :
    lineCommon R ≅ Spec (CommRingCat.of (NativeOrdinaryLineLaurent R)) :=
  exactSpecRingEquiv (nativeOrdinaryLineLaurentEquiv R)

private theorem nativeOrdinaryLinePolynomialEquiv_hom :
    (nativeOrdinaryLinePolynomialEquiv R).toRingHom = nativeOrdinaryLinePolynomialRead R :=
  RingHom.ext (nativeOrdinaryLinePolynomialEquiv_apply R)

theorem nativeOrdinaryMarkedPositive_reads :
    lineLeft R ≫ (nativeOrdinaryMarkedAffineIso R).hom =
      (nativeOrdinaryMarkedCommonIso R).hom ≫ nativeOrdinaryLinePositiveSpec R := by
  have h : (nativeOrdinaryLineLaurentEquiv R).toRingHom.comp
      (algebraMap (Polynomial R) (NativeOrdinaryLineLaurent R)) =
      (lineCommonRead R).comp (nativeOrdinaryLinePolynomialEquiv R).toRingHom := by
    rw [nativeOrdinaryLineLaurentEquiv_read, nativeOrdinaryLinePolynomialEquiv_hom]
    exact nativeOrdinaryLineLaurentRead_pos R
  simpa only [lineLeft, nativeOrdinaryMarkedAffineIso, nativeOrdinaryMarkedCommonIso,
    nativeOrdinaryLinePositiveSpec, exactSpecRingEquiv, exactPrincipalSpec, exactSpecMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp] using
      congrArg (fun g : Polynomial R →+* LineCommonRing R => Spec.map (CommRingCat.ofHom g)) h.symm

theorem nativeOrdinaryMarkedInverse_reads :
    lineRight R ≫ (nativeOrdinaryMarkedAffineIso R).hom =
      (nativeOrdinaryMarkedCommonIso R).hom ≫ nativeOrdinaryLineInverseSpec R := by
  have h : (nativeOrdinaryLineLaurentEquiv R).toRingHom.comp
      (nativeOrdinaryLineInverseRead R) =
      (lineOtherRead R).comp (nativeOrdinaryLinePolynomialEquiv R).toRingHom := by
    rw [nativeOrdinaryLineLaurentEquiv_read, nativeOrdinaryLinePolynomialEquiv_hom]
    exact nativeOrdinaryLineLaurentRead_neg R
  simpa only [lineRight, nativeOrdinaryMarkedAffineIso, nativeOrdinaryMarkedCommonIso,
    nativeOrdinaryLineInverseSpec, exactSpecRingEquiv, exactSpecMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp] using
      congrArg (fun g : Polynomial R →+* LineCommonRing R => Spec.map (CommRingCat.ofHom g)) h.symm

#print axioms nativeOrdinaryMarkedPositive_reads
#print axioms nativeOrdinaryMarkedInverse_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
end
