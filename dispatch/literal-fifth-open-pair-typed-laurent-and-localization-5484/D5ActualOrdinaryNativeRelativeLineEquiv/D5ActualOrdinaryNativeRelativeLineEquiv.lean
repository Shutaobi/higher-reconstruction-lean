import D5ActualOrdinaryPolynomialToNativeRelativeLine

/-! The ordinary polynomial ring and the native single-coordinate
relative-line ring carry the same exact coordinate and scalars. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (R : Type u) [CommRing R]

def nativeRelativeLineToOrdinary : LineAffineRing R →+* Polynomial R :=
    MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)

theorem nativeRelativeLineToOrdinary_C (a : R) :
    nativeRelativeLineToOrdinary R (MvPolynomial.C a) = Polynomial.C a :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem nativeRelativeLineToOrdinary_X :
    nativeRelativeLineToOrdinary R (lineX R) = Polynomial.X :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem ordinaryNativeLine_inverseLeft :
    (nativeOrdinaryLinePolynomialRead R).comp (nativeRelativeLineToOrdinary R) =
      RingHom.id (LineAffineRing R) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, nativeRelativeLineToOrdinary_C,
      nativeOrdinaryLinePolynomialRead_C, RingHom.id_apply]
  · intro a
    cases a
    change nativeOrdinaryLinePolynomialRead R (nativeRelativeLineToOrdinary R (lineX R)) = lineX R
    rw [nativeRelativeLineToOrdinary_X, nativeOrdinaryLinePolynomialRead_X]

private theorem ordinaryNativeLine_inverseRight :
    (nativeRelativeLineToOrdinary R).comp (nativeOrdinaryLinePolynomialRead R) =
      RingHom.id (Polynomial R) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, nativeRelativeLineToOrdinary_C,
      nativeOrdinaryLinePolynomialRead_C, RingHom.id_apply]
  · change nativeRelativeLineToOrdinary R (nativeOrdinaryLinePolynomialRead R Polynomial.X) = Polynomial.X
    rw [nativeOrdinaryLinePolynomialRead_X, nativeRelativeLineToOrdinary_X]

def nativeOrdinaryLinePolynomialEquiv : Polynomial R ≃+* LineAffineRing R :=
  RingEquiv.ofRingHom (nativeOrdinaryLinePolynomialRead R) (nativeRelativeLineToOrdinary R)
    (ordinaryNativeLine_inverseLeft R) (ordinaryNativeLine_inverseRight R)

theorem nativeOrdinaryLinePolynomialEquiv_apply (a : Polynomial R) :
    nativeOrdinaryLinePolynomialEquiv R a = nativeOrdinaryLinePolynomialRead R a := rfl

#print axioms nativeOrdinaryLinePolynomialEquiv
#print axioms nativeOrdinaryLinePolynomialEquiv_apply
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
end
