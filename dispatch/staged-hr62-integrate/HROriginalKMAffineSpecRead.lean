import HROriginalKMSpecHomBySections

/-! Recover the literal coordinate ring homomorphism of a map
between affine spectra. Use the proven section read and affine
target extensionality, not an uninstalled Γ ⊣ Spec construction. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineSpecRead
open HROriginalKMSpecHomBySections
universe u

def nativeSpecMapRead {R S : CommRingCat.{u}} (f : Spec S ⟶ Spec R) : R ⟶ S :=
  (Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ (Scheme.ΓSpecIso S).hom

theorem nativeSpecMapRead_specMap {R S : CommRingCat.{u}} (f : R ⟶ S) :
    nativeSpecMapRead (Spec.map f) = f := by
  rw [nativeSpecMapRead, Scheme.ΓSpecIso_naturality]
  simp

theorem nativeSpecMap_from_read {R S : CommRingCat.{u}} (f : Spec S ⟶ Spec R) :
    Spec.map (nativeSpecMapRead f) = f := by
  apply affineTarget_coordinate_ext
  apply (cancel_mono (Scheme.ΓSpecIso S).hom).mp
  simp only [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc, nativeSpecMapRead]

theorem nativeSpecMapRead_comp {R S T : CommRingCat.{u}} (f : Spec T ⟶ Spec S) (g : Spec S ⟶ Spec R) :
    nativeSpecMapRead (f ≫ g) = nativeSpecMapRead g ≫ nativeSpecMapRead f := by
  simp only [nativeSpecMapRead, Scheme.comp_appTop, Category.assoc, Iso.hom_inv_id_assoc]

theorem nativeSpecMap_injective {R S : CommRingCat.{u}}
    {f g : R ⟶ S} (h : Spec.map f = Spec.map g) : f = g := by
  have h₁ := congrArg nativeSpecMapRead h
  rwa [nativeSpecMapRead_specMap, nativeSpecMapRead_specMap] at h₁

#print axioms nativeSpecMapRead_specMap
#print axioms nativeSpecMap_from_read
#print axioms nativeSpecMapRead_comp
#print axioms nativeSpecMap_injective

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineSpecRead
