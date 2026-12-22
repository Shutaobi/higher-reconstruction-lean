import D5ActualOpenSpecSectionIsoPullbackFace

/-! Put the canonical section-ring reader on the actual inverse open,
when that open is the literal image of the specified chart. The two
readbacks are the genuine section map and global scalar restriction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {R S A : CommRingCat.{u}}

def nativeActualOpenSpecSectionIso_overOpen
    (k : Spec S ⟶ Y) [IsOpenImmersion k] (V : Y.Opens) (same : V = k.opensRange) :
    Y.presheaf.obj (op V) ≅ S :=
  Y.presheaf.mapIso (eqToIso (congrArg op same.symm)) ≪≫ nativeActualOpenSpecSectionIso k

theorem nativeActualOpenSpecSectionIso_overOpen_reads_pullback
    (g : Y ⟶ X) (j : Spec R ⟶ X) (k : Spec S ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion k]
    (a : R ⟶ S) (actual : k ≫ g = Spec.map a ≫ j)
    (same : g ⁻¹ᵁ j.opensRange = k.opensRange) :
    g.app j.opensRange ≫ (nativeActualOpenSpecSectionIso_overOpen k _ same).hom =
      (nativeActualOpenSpecSectionIso j).hom ≫ a := by
  have he : (homOfLE (le_of_eq same.symm)).op = eqToHom (congrArg op same.symm) :=
    Subsingleton.elim _ _
  change g.app j.opensRange ≫
      (Y.presheaf.map (eqToHom (congrArg op same.symm)) ≫ (nativeActualOpenSpecSectionIso k).hom) = _
  rw [← he, ← Category.assoc]
  exact nativeActualOpenSpecSectionIso_pullbackFace g j k a actual (le_of_eq same.symm)

theorem nativeActualOpenSpecSectionIso_overOpen_reads_scalar
    (k : Spec S ⟶ Y) [IsOpenImmersion k] (V : Y.Opens) (same : V = k.opensRange)
    (π : Y ⟶ Spec A) (a : A ⟶ S) (actual : k ≫ π = Spec.map a) (x : A) :
    (nativeActualOpenSpecSectionIso_overOpen k V same).hom.hom
      (nativeActualOpenBaseScalar (nativeActualContractionGammaHom π) V x) = a.hom x := by
  have he : (homOfLE (le_of_eq same.symm)).op = eqToHom (congrArg op same.symm) :=
    Subsingleton.elim _ _
  change (nativeActualOpenSpecSectionIso k).hom.hom
    ((Y.presheaf.map (eqToHom (congrArg op same.symm))).hom
      (nativeActualOpenBaseScalar (nativeActualContractionGammaHom π) V x)) = _
  rw [← he, nativeActualOpenBaseScalar_face]
  exact nativeActualOpenSpecSectionIso_reads_scalar k π a actual x

#print axioms nativeActualOpenSpecSectionIso_overOpen_reads_pullback
#print axioms nativeActualOpenSpecSectionIso_overOpen_reads_scalar
end HigherReconstruction.D5ActualAffine
end
