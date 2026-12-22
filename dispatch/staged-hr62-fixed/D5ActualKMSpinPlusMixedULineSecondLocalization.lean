import D5ActualKMSpinPlusWallMixedLineRead

/-! The literal U line overlap D(u·P_uH) is the actual second
localization of its U line chart D(P_uH), with its original map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusMixedULineCoordinate : ActualKMSpinPlusWallUSixthOpen K :=
  algebraMap (Polynomial (ActualKMSpinPlusWallBase K)) (ActualKMSpinPlusWallUSixthOpen K) Polynomial.X

abbrev ActualKMSpinPlusMixedULineAway :=
  Localization.Away (actualKMSpinPlusMixedULineCoordinate K)

def actualKMSpinPlusMixedULineAwayAlgEquiv :
    ActualKMSpinPlusMixedULineAway K ≃ₐ[Polynomial (ActualKMSpinPlusWallBase K)] ActualKMSpinPlusWallUMixed K := by
  let R := Polynomial (ActualKMSpinPlusWallBase K)
  let A := ActualKMSpinPlusWallUSixthOpen K
  let T := ActualKMSpinPlusMixedULineAway K
  let S := ActualKMSpinPlusWallUMixed K
  let a := actualKMSpinPlusWallUSixthDenom K
  let b : R := Polynomial.X
  letI : IsLocalization.Away (a*b) T := IsLocalization.Away.mul' A T a b
  letI : IsLocalization.Away (a*b) S := by
    rw [mul_comm a b]
    exact (inferInstance : IsLocalization.Away (actualKMSpinPlusWallUMixedDenom K) S)
  exact IsLocalization.algEquiv (Submonoid.powers (a*b)) T S

theorem actualKMSpinPlusMixedULineAwayAlgEquiv_reads (x : ActualKMSpinPlusWallUSixthOpen K) :
    actualKMSpinPlusMixedULineAwayAlgEquiv K (algebraMap _ _ x) = actualKMSpinPlusWallUOpenToMixed K x := by
  let R := Polynomial (ActualKMSpinPlusWallBase K)
  let A := ActualKMSpinPlusWallUSixthOpen K
  let T := ActualKMSpinPlusMixedULineAway K
  let e := actualKMSpinPlusMixedULineAwayAlgEquiv K
  have h : e.toRingHom.comp (algebraMap A T) = actualKMSpinPlusWallUOpenToMixed K := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (actualKMSpinPlusWallUSixthDenom K))
    apply RingHom.ext
    intro a
    change e (algebraMap A T (algebraMap R A a)) = actualKMSpinPlusWallUOpenToMixed K (algebraMap R A a)
    rw [← IsScalarTower.algebraMap_apply R A T]
    exact (e.commutes a).trans (actualKMSpinPlusWallUOpenToMixed_read K a).symm
  exact RingHom.congr_fun h x

#print axioms actualKMSpinPlusMixedULineAwayAlgEquiv
#print axioms actualKMSpinPlusMixedULineAwayAlgEquiv_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
