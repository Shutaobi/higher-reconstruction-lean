import Mathlib.AlgebraicGeometry.OpenImmersion
import D5NativeKMBasePrincipalRingFace
import D5ActualContractionGammaHomNaturality

/-! The canonical affine section ring for the exact image of an
open immersion from Spec. The global map readback is the actual
appTop followed by ΓSpec, not an arbitrary isomorphism of rings. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R S : CommRingCat.{u}}

private theorem actualOpenSpecRange_top_le (j : Spec R ⟶ X) [IsOpenImmersion j] :
    (⊤ : (Spec R).Opens) ≤ j ⁻¹ᵁ j.opensRange :=
  le_of_eq (j.preimage_opensRange).symm

private theorem actualOpenSpecApp_isIso (j : Spec R ⟶ X) [IsOpenImmersion j] :
    IsIso (j.appLE j.opensRange ⊤ (actualOpenSpecRange_top_le j)) := by
  letI := j.isIso_app j.opensRange le_rfl
  have hmap : (homOfLE (actualOpenSpecRange_top_le j)).op =
      eqToHom (congrArg op j.preimage_opensRange) := Subsingleton.elim _ _
  change IsIso (j.app j.opensRange ≫ (Spec R).presheaf.map (homOfLE (actualOpenSpecRange_top_le j)).op)
  rw [hmap]
  infer_instance

def nativeActualOpenSpecSectionIso (j : Spec R ⟶ X) [IsOpenImmersion j] :
    X.presheaf.obj (op j.opensRange) ≅ R := by
  letI := actualOpenSpecApp_isIso j
  exact asIso (j.appLE j.opensRange ⊤ (actualOpenSpecRange_top_le j)) ≪≫ Scheme.ΓSpecIso R

theorem nativeActualOpenSpecSectionIso_read_global
    (j : Spec R ⟶ X) [IsOpenImmersion j] :
    X.presheaf.map (homOfLE (show j.opensRange ≤ ⊤ from le_top)).op ≫
      (nativeActualOpenSpecSectionIso j).hom = j.appTop ≫ (Scheme.ΓSpecIso R).hom := by
  change X.presheaf.map (homOfLE (show j.opensRange ≤ ⊤ from le_top)).op ≫
      (j.appLE j.opensRange ⊤ (actualOpenSpecRange_top_le j) ≫ (Scheme.ΓSpecIso R).hom) = _
  rw [← Category.assoc, appTop_principalFace_square j _ _ _]
  have htop : (homOfLE (show (⊤ : (Spec R).Opens) ≤ ⊤ from le_top)).op =
      𝟙 (op (⊤ : (Spec R).Opens)) := Subsingleton.elim _ _
  rw [htop, CategoryTheory.Functor.map_id (Spec R).presheaf (op (⊤ : (Spec R).Opens)), Category.comp_id]

theorem nativeActualOpenSpecSectionIso_reads_scalar
    (j : Spec R ⟶ X) [IsOpenImmersion j] (π : X ⟶ Spec S) (a : S ⟶ R)
    (read : j ≫ π = Spec.map a) (b : S) :
    (nativeActualOpenSpecSectionIso j).hom.hom
      (nativeActualOpenBaseScalar (nativeActualContractionGammaHom π) j.opensRange b) = a.hom b := by
  let r := X.presheaf.map (homOfLE (show j.opensRange ≤ ⊤ from le_top)).op
  let E := (nativeActualOpenSpecSectionIso j).hom
  have hcat : (Scheme.ΓSpecIso S).inv ≫ π.appTop ≫ r ≫ E = a := by
    rw [nativeActualOpenSpecSectionIso_read_global j]
    calc
      _ = (Scheme.ΓSpecIso S).inv ≫ (π.appTop ≫ j.appTop) ≫ (Scheme.ΓSpecIso R).hom := by simp only [Category.assoc]
      _ = (Scheme.ΓSpecIso S).inv ≫ (Spec.map a).appTop ≫ (Scheme.ΓSpecIso R).hom := by
        rw [← Scheme.comp_appTop j π, read]
      _ = a := by rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality a, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun f : S ⟶ R => f.hom b) hcat

#print axioms nativeActualOpenSpecSectionIso
#print axioms nativeActualOpenSpecSectionIso_read_global
#print axioms nativeActualOpenSpecSectionIso_reads_scalar
end HigherReconstruction.D5ActualAffine
end
