import D5ActualOrdinaryReciprocalLineMarkedIso
import D5ActualOrdinaryReciprocalLineBase

/-! The existing ordinary reciprocal presentation and the native marked
projective line agree over the literal coefficient ring. The ordinary
structural morphism is the one glued independently from Polynomial.C. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMPrincipalRingScheme
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (R : Type u) [CommRing R]

private theorem nativeOrdinaryMarkedAffineIso_inv_toBase :
    (nativeOrdinaryMarkedAffineIso R).inv ≫ lineAffineToBase R =
      nativeOrdinaryLineAffineToBase R := by
  have h : (nativeOrdinaryLinePolynomialEquiv R).symm.toRingHom.comp
      (MvPolynomial.C : R →+* LineAffineRing R) = (Polynomial.C : R →+* Polynomial R) := by
    apply RingHom.ext
    intro a
    let e := nativeOrdinaryLinePolynomialEquiv R
    have he : e (Polynomial.C a) = MvPolynomial.C a :=
      (nativeOrdinaryLinePolynomialEquiv_apply R (Polynomial.C a)).trans
        (nativeOrdinaryLinePolynomialRead_C R a)
    change e.symm (MvPolynomial.C a) = Polynomial.C a
    rw [← he, e.symm_apply_apply]
  simpa only [nativeOrdinaryMarkedAffineIso, nativeOrdinaryLineAffineToBase, lineAffineToBase,
    exactSpecRingEquiv, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp] using
      congrArg (fun g : R →+* Polynomial R => Spec.map (CommRingCat.ofHom g)) h

theorem nativeOrdinaryMarkedProjectiveIso_overBase :
    (nativeOrdinaryMarkedProjectiveIso R).hom ≫ lineToBase R =
      nativeOrdinaryReciprocalLineToBase R := by
  let A := Spec (CommRingCat.of (Polynomial R))
  let j := nativeOrdinaryReciprocalLineIncl R false
  let k := nativeOrdinaryReciprocalLineIncl R true
  letI : IsOpenImmersion j := nativeOrdinaryReciprocalLineIncl_open R false
  letI : IsOpenImmersion k := nativeOrdinaryReciprocalLineIncl_open R true
  have hb (b : Bool) : actualTwoOpenLeg j k b = nativeOrdinaryReciprocalLineIncl R b := by
    cases b <;> rfl
  have cov (x : NativeOrdinaryReciprocalLine R) :
      ∃ (b : Bool) (y : side A A b), (actualTwoOpenLeg j k b).base y = x := by
    obtain ⟨b, y, hy⟩ := nativeOrdinaryReciprocalLine_covers R x
    exact ⟨b, y, (congrArg (fun m => m.base y) (hb b)).trans hy⟩
  apply (actualTwoOpenCover j k cov).hom_ext
  intro b
  change actualTwoOpenLeg j k b ≫ ((nativeOrdinaryMarkedProjectiveIso R).hom ≫ lineToBase R) =
    actualTwoOpenLeg j k b ≫ nativeOrdinaryReciprocalLineToBase R
  rw [hb b, ← Category.assoc, nativeOrdinaryMarkedProjectiveIso_read]
  cases b
  · change ((nativeOrdinaryMarkedAffineIso R).inv ≫ lineInclude R false) ≫ lineToBase R =
      nativeOrdinaryReciprocalLineIncl R false ≫ nativeOrdinaryReciprocalLineToBase R
    rw [Category.assoc, lineInclude_toBase, nativeOrdinaryMarkedAffineIso_inv_toBase,
      nativeOrdinaryReciprocalLineToBase_left]
  · change ((nativeOrdinaryMarkedAffineIso R).inv ≫ lineInclude R true) ≫ lineToBase R =
      nativeOrdinaryReciprocalLineIncl R true ≫ nativeOrdinaryReciprocalLineToBase R
    rw [Category.assoc, lineInclude_toBase, nativeOrdinaryMarkedAffineIso_inv_toBase,
      nativeOrdinaryReciprocalLineToBase_right]

#print axioms nativeOrdinaryMarkedProjectiveIso_overBase
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
end
