import D5ActualStructureScalarLocalizedCut
import D5ActualNativeSixEndPushFromTwoPrincipalWitnesses

/-! Extract the literal scalar ring localization from a genuine
inverse principal chart. The same scalar map is used; this does not
invoke the End comparison, finiteness, or duality. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}

theorem nativeActualStructureCutRingLocalization_of_witness
    (π : X ⟶ Spec R) (a : R) (w : NativeActualContractionPrincipalWitness π a) :
    nativeActualStructureCutRingLocalization π (π ⁻¹ᵁ (PrimeSpectrum.basicOpen a)) a := by
  let W := π ⁻¹ᵁ (PrimeSpectrum.basicOpen a)
  let L := Localization.Away a
  let b : R ⟶ CommRingCat.of L := CommRingCat.ofHom (algebraMap R L)
  letI : IsOpenImmersion w.j := w.immersion
  let std : Algebra R L := inferInstance
  have hstd : @IsLocalization R _ (Submonoid.powers a) L _ std := inferInstance
  have awayLoc :
      letI : Algebra R (CommRingCat.of L) := b.hom.toAlgebra
      IsLocalization (Submonoid.powers a) (CommRingCat.of L) := by
    have heq : std = (show Algebra R L from b.hom.toAlgebra) :=
      Algebra.algebra_ext _ _ (fun _ => rfl)
    change @IsLocalization R _ (Submonoid.powers a) L _ b.hom.toAlgebra
    exact @Eq.ndrec (Algebra R L) std
      (fun z => @IsLocalization R _ (Submonoid.powers a) L _ z) hstd b.hom.toAlgebra heq
  exact nativeActualContractionOpen_ringLoc_of_chart_read π w.j W w.range b w.scalar
    (Submonoid.powers a) awayLoc

#print axioms nativeActualStructureCutRingLocalization_of_witness
end HigherReconstruction.D5ActualAffine
end
