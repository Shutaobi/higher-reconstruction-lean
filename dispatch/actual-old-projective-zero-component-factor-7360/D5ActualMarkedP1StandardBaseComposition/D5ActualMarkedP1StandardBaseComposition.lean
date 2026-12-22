import HROriginalKMMarkedP1StandardBaseMap

/-! Composition of the already defined coefficient-change
morphisms on the *same* reciprocal standard P1, read on both
original affine charts. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMPrincipalRingScheme
universe u
variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
variable (s : R →+* B) (t : B →+* C)

theorem lineAffineBaseMap_comp_actual :
    (lineAffineBaseMap t).comp (lineAffineBaseMap s) = lineAffineBaseMap (t.comp s) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [lineAffineBaseMap, RingHom.comp_apply, MvPolynomial.map_C]
  · intro j
    simp only [lineAffineBaseMap, RingHom.comp_apply, MvPolynomial.map_X]

theorem lineStdAffineMap_comp_actual :
    lineStdAffineMap t ≫ lineStdAffineMap s = lineStdAffineMap (t.comp s) := by
  simp only [lineStdAffineMap, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    lineAffineBaseMap_comp_actual]

theorem lineStandardBaseChangeMap_comp_actual :
    lineStandardBaseChangeMap t ≫ lineStandardBaseChangeMap s =
      lineStandardBaseChangeMap (t.comp s) := by
  apply (markedP1StdCover C).hom_ext
  intro a
  change lineInclude C a ≫ (lineStandardBaseChangeMap t ≫ lineStandardBaseChangeMap s) =
    lineInclude C a ≫ lineStandardBaseChangeMap (t.comp s)
  calc
    lineInclude C a ≫ (lineStandardBaseChangeMap t ≫ lineStandardBaseChangeMap s) =
        (lineInclude C a ≫ lineStandardBaseChangeMap t) ≫ lineStandardBaseChangeMap s :=
      (Category.assoc _ _ _).symm
    _ = (lineStdAffineMap t ≫ lineInclude B a) ≫ lineStandardBaseChangeMap s := by
      rw [lineStandardBaseChangeMap_chart]
    _ = lineStdAffineMap t ≫ (lineStdAffineMap s ≫ lineInclude R a) := by
      rw [Category.assoc, lineStandardBaseChangeMap_chart]
    _ = lineStdAffineMap (t.comp s) ≫ lineInclude R a := by
      rw [← Category.assoc, lineStdAffineMap_comp_actual]
    _ = lineInclude C a ≫ lineStandardBaseChangeMap (t.comp s) :=
      (lineStandardBaseChangeMap_chart (t.comp s) a).symm

#print axioms lineAffineBaseMap_comp_actual
#print axioms lineStdAffineMap_comp_actual
#print axioms lineStandardBaseChangeMap_comp_actual
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
end
