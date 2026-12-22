import D5ActualContractionGammaHomNaturality
import D5ActualSectionsEndFaceComposition
import HROriginalKMSpecHomBySections
import Mathlib.AlgebraicGeometry.Restrict

/-! The actual affine chart leg of f reads the same ring map
R → Γ(X,U) as the closed-fibre chart construction. No chosen
scheme equality into the contraction target is an input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecHomBySections
universe u
variable {X : Scheme.{u}} {R A : CommRingCat.{u}}

theorem nativeSameFOpenChartRestrictionToTop (U : X.Opens) :
    X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ U.topIso.inv = U.ι.appTop := by
  calc
    _ = X.presheaf.map ((homOfLE (le_top : U ≤ ⊤)).op ≫ (eqToHom U.ι_image_top).op) := by
      simp only [Functor.map_comp, Scheme.Opens.topIso_inv]
    _ = _ :=
      (congrArg (fun q : op (⊤ : X.Opens) ⟶ op (U.ι ''ᵁ (⊤ : (U : Scheme).Opens)) =>
        X.presheaf.map q) (Subsingleton.elim _ _)).trans (Scheme.Opens.ι_appTop U).symm

def nativeSameFOpenChartSectionIso (U : X.Opens) (e : Spec A ≅ (U : Scheme)) :
    Γ(X, U) ≅ A :=
  U.topIso.symm ≪≫ asIso e.hom.appTop ≪≫ Scheme.ΓSpecIso A

abbrev nativeSameFOpenChartScalarCat (f : X ⟶ Spec R) (U : X.Opens) : R ⟶ Γ(X, U) :=
  ((Scheme.ΓSpecIso R).inv ≫ f.appTop) ≫ X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op

theorem nativeSameFOpenChartScalarCat_hom (f : X ⟶ Spec R) (U : X.Opens) :
    (nativeSameFOpenChartScalarCat f U).hom =
      nativeActualOpenBaseScalar (nativeActualContractionGammaHom f) U := rfl

def nativeSameFOpenChartBaseRingMap
    (f : X ⟶ Spec R) (U : X.Opens) (e : Spec A ≅ (U : Scheme)) : R ⟶ A :=
  nativeSameFOpenChartScalarCat f U ≫ (nativeSameFOpenChartSectionIso U e).hom

theorem nativeSameFOpenChartToBase
    (f : X ⟶ Spec R) (U : X.Opens) (e : Spec A ≅ (U : Scheme)) :
    (e.hom ≫ U.ι) ≫ f = Spec.map (nativeSameFOpenChartBaseRingMap f U e) := by
  apply affineTarget_coordinate_ext
  rw [← Scheme.ΓSpecIso_inv_naturality]
  change _ = ((((Scheme.ΓSpecIso R).inv ≫ f.appTop) ≫
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) ≫
        (U.topIso.inv ≫ e.hom.appTop ≫ (Scheme.ΓSpecIso A).hom)) ≫
      (Scheme.ΓSpecIso A).inv
  simp only [Scheme.comp_appTop, ← nativeSameFOpenChartRestrictionToTop,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

def nativeSameFOpenSpecGammaIncl (U : X.Opens) (e : Spec A ≅ (U : Scheme)) :
    Spec (Γ(X, U)) ⟶ X :=
  Spec.map (nativeSameFOpenChartSectionIso U e).inv ≫ (e.hom ≫ U.ι)

theorem nativeSameFOpenSpecGammaIncl_toBase
    (f : X ⟶ Spec R) (U : X.Opens) (e : Spec A ≅ (U : Scheme)) :
    nativeSameFOpenSpecGammaIncl U e ≫ f =
      Spec.map (nativeSameFOpenChartScalarCat f U) := by
  let c := nativeSameFOpenChartSectionIso U e
  calc
    _ = Spec.map c.inv ≫ ((e.hom ≫ U.ι) ≫ f) := by
      simp only [c, nativeSameFOpenSpecGammaIncl, Category.assoc]
    _ = Spec.map c.inv ≫ Spec.map (nativeSameFOpenChartBaseRingMap f U e) :=
      congrArg (fun g : Spec A ⟶ Spec R => Spec.map c.inv ≫ g) (nativeSameFOpenChartToBase f U e)
    _ = _ := by
      rw [← Spec.map_comp]
      change Spec.map ((nativeSameFOpenChartScalarCat f U ≫ c.hom) ≫ c.inv) = _
      rw [Category.assoc, c.hom_inv_id, Category.comp_id]

#print axioms nativeSameFOpenChartRestrictionToTop
#print axioms nativeSameFOpenChartScalarCat_hom
#print axioms nativeSameFOpenChartToBase
#print axioms nativeSameFOpenSpecGammaIncl_toBase
end HigherReconstruction.D5ActualAffine
end
