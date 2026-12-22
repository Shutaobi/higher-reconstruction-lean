import D5ActualOrdinaryNativeRelativeLineEquiv

/-! Identify the ordinary Laurent read with the actual native
standard projective-line overlap. In particular the ordinary
reciprocal polynomial map is an actual open immersion on Spec. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMPrincipalRingScheme
universe u
variable (R : Type u) [CommRing R]

private theorem nativeOrdinaryLinePolynomialEquiv_powers :
    (Submonoid.powers (Polynomial.X : Polynomial R)).map (nativeOrdinaryLinePolynomialEquiv R).toMonoidHom =
      Submonoid.powers (lineX R) := by
  rw [Submonoid.map_powers]
  exact congrArg Submonoid.powers (nativeOrdinaryLinePolynomialRead_X R)

def nativeOrdinaryLineLaurentEquiv : NativeOrdinaryLineLaurent R ≃+* LineCommonRing R :=
  IsLocalization.ringEquivOfRingEquiv (NativeOrdinaryLineLaurent R) (LineCommonRing R)
    (nativeOrdinaryLinePolynomialEquiv R) (nativeOrdinaryLinePolynomialEquiv_powers R)

theorem nativeOrdinaryLineLaurentEquiv_read :
    (nativeOrdinaryLineLaurentEquiv R).toRingHom = nativeOrdinaryLineLaurentRead R := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial R))
  apply RingHom.ext
  intro a
  change nativeOrdinaryLineLaurentEquiv R (algebraMap (Polynomial R) (NativeOrdinaryLineLaurent R) a) =
    nativeOrdinaryLineLaurentRead R (algebraMap (Polynomial R) (NativeOrdinaryLineLaurent R) a)
  exact (IsLocalization.ringEquivOfRingEquiv_eq (S := NativeOrdinaryLineLaurent R) (Q := LineCommonRing R)
    (nativeOrdinaryLinePolynomialEquiv_powers R) a).trans
      (DFunLike.congr_fun (nativeOrdinaryLineLaurentRead_pos R) a).symm

theorem nativeOrdinaryLineInverseRead_open :
    IsOpenImmersion (exactSpecMap (nativeOrdinaryLineInverseRead R)) := by
  let e := nativeOrdinaryLineLaurentEquiv R
  let l := nativeOrdinaryLinePolynomialEquiv R
  have h : nativeOrdinaryLineInverseRead R =
      e.symm.toRingHom.comp ((lineOtherRead R).comp l.toRingHom) := by
    apply RingHom.ext
    intro a
    apply e.injective
    change e (nativeOrdinaryLineInverseRead R a) = e (e.symm (lineOtherRead R (l a)))
    rw [e.apply_symm_apply]
    exact (congrArg (fun m : NativeOrdinaryLineLaurent R →+* LineCommonRing R => m (nativeOrdinaryLineInverseRead R a))
      (nativeOrdinaryLineLaurentEquiv_read R)).trans (DFunLike.congr_fun (nativeOrdinaryLineLaurentRead_neg R) a)
  have he : exactSpecMap (nativeOrdinaryLineInverseRead R) =
      (exactSpecRingEquiv e.symm).hom ≫ lineRight R ≫ (exactSpecRingEquiv l).hom := by
    rw [h]
    simp only [exactSpecMap, exactSpecRingEquiv, lineRight, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [he]
  infer_instance

#print axioms nativeOrdinaryLineLaurentEquiv_read
#print axioms nativeOrdinaryLineInverseRead_open
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
end
