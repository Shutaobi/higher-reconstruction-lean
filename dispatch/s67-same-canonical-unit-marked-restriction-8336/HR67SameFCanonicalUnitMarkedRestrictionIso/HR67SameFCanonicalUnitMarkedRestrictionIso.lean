import D5ActualRelativeSectionUnitMarkedSummand
import D5ActualRelativeStructureUnitCanonical

/-! Trivialize the same given canonical line restriction, using both
literal units and reading both lifts. This does not construct the
reduced fibre or the given canonical line unit. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory NativeActualRelativeSectionUnit
universe u
variable {X C : Scheme.{u}} {i : C ⟶ X}
variable {A B D : X.Modules} {M N : C.Modules}

private theorem pre_id (η : NativeActualRelativeSectionUnit i A M) :
    η.precomposeOriginalModule (𝟙 A) = η := by
  apply eq_of_nat
  ext W x
  rfl

private theorem pre_comp (η : NativeActualRelativeSectionUnit i D M)
    (f : A ⟶ B) (g : B ⟶ D) :
    η.precomposeOriginalModule (f ≫ g) =
      (η.precomposeOriginalModule g).precomposeOriginalModule f := by
  apply eq_of_nat
  ext W x
  rfl

private theorem pre_post (η : NativeActualRelativeSectionUnit i B M)
    (f : A ⟶ B) (h : M ⟶ N) :
    (η.precomposeOriginalModule f).postcompose h =
      (η.postcompose h).precomposeOriginalModule f := by
  apply eq_of_nat
  ext W x
  rfl

variable (i) {L : X.Modules} {LC : C.Modules}
variable (e : nativeStructureModule X ≅ L)
  (η : NativeActualRelativeSectionUnit i L LC) (hη : η.IsCanonicalPullbackUnit)

def nativeSameFCanonicalUnitMarkedRestrictionIso : nativeStructureModule C ≅ LC := by
  let σ := nativeActualRelativeStructureUnit i
  have hσ : σ.IsCanonicalPullbackUnit := nativeActualRelativeStructureUnit_isCanonical i
  let ξ := η.precomposeOriginalModule e.hom
  let ζ := σ.precomposeOriginalModule e.inv
  let j := σ.fromCanonical ξ hσ
  let p := η.fromCanonical ζ hη
  have hj : σ.postcompose j = ξ := σ.fromCanonical_reads ξ hσ
  have hp : η.postcompose p = ζ := η.fromCanonical_reads ζ hη
  refine { hom := j, inv := p, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply (hσ (nativeStructureModule C)).1
    change σ.postcompose (j ≫ p) = σ.postcompose (𝟙 (nativeStructureModule C))
    rw [postcompose_comp, hj]
    change (η.precomposeOriginalModule e.hom).postcompose p = _
    rw [pre_post, hp]
    change (σ.precomposeOriginalModule e.inv).precomposeOriginalModule e.hom = _
    rw [← pre_comp, e.hom_inv_id, pre_id, postcompose_id]
  · apply (hη LC).1
    change η.postcompose (p ≫ j) = η.postcompose (𝟙 LC)
    rw [postcompose_comp, hp]
    change (σ.precomposeOriginalModule e.inv).postcompose j = _
    rw [pre_post, hj]
    change (η.precomposeOriginalModule e.hom).precomposeOriginalModule e.inv = _
    rw [← pre_comp, e.inv_hom_id, pre_id, postcompose_id]

theorem nativeSameFCanonicalUnitMarkedRestrictionIso_hom_reads :
    (nativeActualRelativeStructureUnit i).postcompose
        (nativeSameFCanonicalUnitMarkedRestrictionIso i e η hη).hom =
      η.precomposeOriginalModule e.hom :=
  (nativeActualRelativeStructureUnit i).fromCanonical_reads _
    (nativeActualRelativeStructureUnit_isCanonical i)

theorem nativeSameFCanonicalUnitMarkedRestrictionIso_inv_reads :
    η.postcompose (nativeSameFCanonicalUnitMarkedRestrictionIso i e η hη).inv =
      (nativeActualRelativeStructureUnit i).precomposeOriginalModule e.inv :=
  η.fromCanonical_reads _ hη

#print axioms nativeSameFCanonicalUnitMarkedRestrictionIso
#print axioms nativeSameFCanonicalUnitMarkedRestrictionIso_hom_reads
#print axioms nativeSameFCanonicalUnitMarkedRestrictionIso_inv_reads
end HigherReconstruction.D5ActualAffine
end
