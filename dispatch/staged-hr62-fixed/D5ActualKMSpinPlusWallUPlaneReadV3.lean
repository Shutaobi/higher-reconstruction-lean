import D5ActualKMSpinPlusWallUAmbientPolynomialPushout

/-! Both old U variables and every original Cartan scalar read in the
pre-localization affine plane used by the actual U wall pushout. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

local instance actualKMSpinPlusUPlaneAlgebra :
    Algebra (OriginalSixthBase K) (OldUBase K) :=
  (oldUSixthBScalar K).toAlgebra

private def actualWallOldUReindex : OldUParam → (Bool ⊕ Fin 5)
  | .v => .inl false
  | .z => .inl true
  | .root i => .inr i

def actualKMSpinPlusWallUPlaneRead : OldUBase K →+* ActualKMSpinPlusWallUPlane K :=
  (actualKMSpinPlusWallUAmbientSpecialize K).comp (oldUBase_polynomial_over_originalB K).toRingHom

theorem actualKMSpinPlusWallUPlaneRead_u :
    actualKMSpinPlusWallUPlaneRead K (oldUV K) = MvPolynomial.X false := by
  change (actualKMSpinPlusWallUAmbientSpecialize K)
    (MvPolynomial.sumToIter K Bool (Fin 5)
      (MvPolynomial.rename actualWallOldUReindex (MvPolynomial.X OldUParam.v))) = _
  rw [MvPolynomial.rename_X,
    show actualWallOldUReindex OldUParam.v = Sum.inl false from rfl,
    MvPolynomial.sumToIter_Xl]
  exact MvPolynomial.map_X _ false

theorem actualKMSpinPlusWallUPlaneRead_Z :
    actualKMSpinPlusWallUPlaneRead K (oldUZ K) = MvPolynomial.X true := by
  change (actualKMSpinPlusWallUAmbientSpecialize K)
    (MvPolynomial.sumToIter K Bool (Fin 5)
      (MvPolynomial.rename actualWallOldUReindex (MvPolynomial.X OldUParam.z))) = _
  rw [MvPolynomial.rename_X,
    show actualWallOldUReindex OldUParam.z = Sum.inl true from rfl,
    MvPolynomial.sumToIter_Xl]
  exact MvPolynomial.map_X _ true

theorem actualKMSpinPlusWallUPlaneRead_C (b : OriginalSixthBase K) :
    actualKMSpinPlusWallUPlaneRead K (oldUSixthBScalar K b) =
      MvPolynomial.C (actualKMSpinPlusWallRead K b) := by
  let e := oldUBase_polynomial_over_originalB K
  have h : e (oldUSixthBScalar K b) = MvPolynomial.C b := e.commutes b
  change MvPolynomial.map (actualKMSpinPlusWallRead K) (e (oldUSixthBScalar K b)) = _
  rw [h,MvPolynomial.map_C]

#print axioms actualKMSpinPlusWallUPlaneRead_u
#print axioms actualKMSpinPlusWallUPlaneRead_Z
#print axioms actualKMSpinPlusWallUPlaneRead_C
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
