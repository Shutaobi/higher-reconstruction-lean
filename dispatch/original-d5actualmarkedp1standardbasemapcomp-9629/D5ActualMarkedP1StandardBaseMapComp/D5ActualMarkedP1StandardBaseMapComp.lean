import HROriginalKMMarkedP1StandardBaseMap

/-! Composition on the same two genuine affine charts of the native
standard projective line. No change of projective coordinates or
choice of a projective-line isomorphism is made. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMPrincipalRingScheme
universe u
variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]

private theorem lineStdAffineMap_comp (s : R →+* B) (t : B →+* C) :
    lineStdAffineMap t ≫ lineStdAffineMap s = lineStdAffineMap (t.comp s) := by
  have h : (lineAffineBaseMap t).comp (lineAffineBaseMap s) = lineAffineBaseMap (t.comp s) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [lineAffineBaseMap, RingHom.comp_apply, MvPolynomial.map_C]
    · intro i
      simp only [lineAffineBaseMap, RingHom.comp_apply, MvPolynomial.map_X]
  simp only [lineStdAffineMap, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem lineStandardBaseChangeMap_comp (s : R →+* B) (t : B →+* C) :
    lineStandardBaseChangeMap t ≫ lineStandardBaseChangeMap s = lineStandardBaseChangeMap (t.comp s) := by
  apply (markedP1StdCover C).hom_ext
  intro a
  change lineInclude C a ≫ (lineStandardBaseChangeMap t ≫ lineStandardBaseChangeMap s) =
    lineInclude C a ≫ lineStandardBaseChangeMap (t.comp s)
  calc
    _ = lineStdAffineMap t ≫ (lineInclude B a ≫ lineStandardBaseChangeMap s) := by
      rw [← Category.assoc, lineStandardBaseChangeMap_chart, Category.assoc]
    _ = (lineStdAffineMap t ≫ lineStdAffineMap s) ≫ lineInclude R a := by
      rw [lineStandardBaseChangeMap_chart, Category.assoc]
    _ = _ := by rw [lineStdAffineMap_comp, lineStandardBaseChangeMap_chart]

#print axioms lineStandardBaseChangeMap_comp
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
end
