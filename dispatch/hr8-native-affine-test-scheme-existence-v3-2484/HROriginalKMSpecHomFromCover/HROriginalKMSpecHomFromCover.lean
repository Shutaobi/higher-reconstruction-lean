import HROriginalKMSpecHomBySections
import HROriginalKMGlobalSectionsCover

/-! Build an actual morphism into Spec from a homomorphism of global
sections, by gluing its restrictions on the existing affine cover.
No use of the unavailable general Γ/Spec adjunction objects. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecHomFromCover

open HROriginalKMSpecHomBySections HROriginalKMGlobalSectionsCover

universe u
variable (X : Scheme.{u}) {R : CommRingCat.{u}}
variable (φ : R ⟶ Γ(X, ⊤))

private def specLocalRing (x : X) : CommRingCat.{u} :=
  (X.local_affine x).choose_spec.choose

def affineCoverSpecPatch (x : X) : X.affineCover.X x ⟶ Spec R :=
  Spec.map ((φ ≫ (X.affineCover.f x).appTop) ≫ (Scheme.ΓSpecIso (specLocalRing X x)).hom)

theorem affineCoverSpecPatch_reads (x : X) :
    (Scheme.ΓSpecIso R).inv ≫ (affineCoverSpecPatch X φ x).appTop =
      φ ≫ (X.affineCover.f x).appTop := by
  exact (Scheme.ΓSpecIso_inv_naturality
    ((φ ≫ (X.affineCover.f x).appTop) ≫ (Scheme.ΓSpecIso (specLocalRing X x)).hom)).symm.trans (by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id])

private theorem affineCoverSpecPatch_compatible (x y : X) :
    pullback.fst (X.affineCover.f x) (X.affineCover.f y) ≫ affineCoverSpecPatch X φ x =
      pullback.snd (X.affineCover.f x) (X.affineCover.f y) ≫ affineCoverSpecPatch X φ y := by
  apply affineTarget_coordinate_ext
  simp only [Scheme.comp_appTop, ← Category.assoc, affineCoverSpecPatch_reads]
  simpa only [Scheme.comp_appTop, Category.assoc] using
    congrArg (fun p : pullback (X.affineCover.f x) (X.affineCover.f y) ⟶ X => φ ≫ p.appTop)
      (pullback.condition (f := X.affineCover.f x) (g := X.affineCover.f y))

def schemeMapToSpec : X ⟶ Spec R :=
  X.affineCover.glueMorphisms (affineCoverSpecPatch X φ) (affineCoverSpecPatch_compatible X φ)

theorem schemeMapToSpec_on_affine (x : X) :
    X.affineCover.f x ≫ schemeMapToSpec X φ = affineCoverSpecPatch X φ x :=
  X.affineCover.ι_glueMorphisms _ _ x

theorem schemeMapToSpec_reads :
    (Scheme.ΓSpecIso R).inv ≫ (schemeMapToSpec X φ).appTop = φ := by
  apply globalSectionsMap_ext_of_openCover X.affineCover
  intro x
  calc
    _ = (Scheme.ΓSpecIso R).inv ≫ (X.affineCover.f x ≫ schemeMapToSpec X φ).appTop := by
      simp only [Scheme.comp_appTop, Category.assoc]
    _ = _ := by rw [schemeMapToSpec_on_affine, affineCoverSpecPatch_reads]

#print axioms affineCoverSpecPatch_reads
#print axioms schemeMapToSpec_on_affine
#print axioms schemeMapToSpec_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecHomFromCover
