import HROriginalKMAffineSpecRead
import Mathlib.AlgebraicGeometry.Restrict

/-! Coordinate reads on actual affine open immersions are exactly
structure-sheaf restrictions. This uses Mathlib's actual natural
isomorphism from global sections of open subschemes to O_X. -/
open AlgebraicGeometry CategoryTheory Opposite
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineOpenStructureSections
open HROriginalKMAffineSpecRead
universe u

def nativeAffineOpenSectionsIso {X : Scheme.{u}} (U : X.Opens) {R : CommRingCat.{u}}
    (e : Spec R ≅ (U : Scheme.{u})) : Γ(X, U) ≅ R :=
  U.topIso.symm ≪≫ Scheme.Γ.mapIso e.op ≪≫ Scheme.ΓSpecIso R

theorem nativeOpenTopIso_restriction {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) :
    X.presheaf.map (homOfLE h).op ≫ V.topIso.inv = U.topIso.inv ≫ (X.homOfLE h).appTop := by
  have hn := X.restrictFunctorΓ.hom.naturality (homOfLE h).op
  change (X.homOfLE h).appTop ≫ V.topIso.hom =
    U.topIso.hom ≫ X.presheaf.map (homOfLE h).op at hn
  apply (cancel_mono V.topIso.hom).mp
  calc
    _ = X.presheaf.map (homOfLE h).op := by simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    _ = U.topIso.inv ≫ (U.topIso.hom ≫ X.presheaf.map (homOfLE h).op) := (Iso.inv_hom_id_assoc U.topIso _).symm
    _ = _ := by rw [← hn,← Category.assoc]

theorem nativeAffineOpenSectionsIso_natural {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U)
    {R S : CommRingCat.{u}} (e : Spec R ≅ (U : Scheme.{u})) (d : Spec S ≅ (V : Scheme.{u}))
    (f : Spec S ⟶ Spec R) (hf : f ≫ e.hom = d.hom ≫ X.homOfLE h) :
    X.presheaf.map (homOfLE h).op ≫ (nativeAffineOpenSectionsIso V d).hom =
      (nativeAffineOpenSectionsIso U e).hom ≫ nativeSpecMapRead f := by
  let r := X.presheaf.map (homOfLE h).op
  have ht : e.hom.appTop ≫ f.appTop = (X.homOfLE h).appTop ≫ d.hom.appTop := by
    simpa only [Scheme.comp_appTop] using (congrArg (fun g : Spec S ⟶ (U : Scheme.{u}) => g.appTop) hf)
  have hr : r ≫ V.topIso.inv = U.topIso.inv ≫ (X.homOfLE h).appTop := nativeOpenTopIso_restriction h
  change r ≫ ((V.topIso.inv ≫ d.hom.appTop) ≫ (Scheme.ΓSpecIso S).hom) =
    ((U.topIso.inv ≫ e.hom.appTop) ≫ (Scheme.ΓSpecIso R).hom) ≫ nativeSpecMapRead f
  calc
    _ = ((r ≫ V.topIso.inv) ≫ d.hom.appTop) ≫ (Scheme.ΓSpecIso S).hom := by simp only [Category.assoc]
    _ = ((U.topIso.inv ≫ (X.homOfLE h).appTop) ≫ d.hom.appTop) ≫ (Scheme.ΓSpecIso S).hom := by rw [hr]
    _ = (U.topIso.inv ≫ (e.hom.appTop ≫ f.appTop)) ≫ (Scheme.ΓSpecIso S).hom := by
      rw [Category.assoc U.topIso.inv,ht]
    _ = _ := by simp only [nativeSpecMapRead,Category.assoc,Iso.hom_inv_id_assoc]

def nativeAffineImmersionSectionsIso {X : Scheme.{u}} {R : CommRingCat.{u}}
    (j : Spec R ⟶ X) [IsOpenImmersion j] : Γ(X, j.opensRange) ≅ R :=
  nativeAffineOpenSectionsIso j.opensRange j.isoOpensRange

theorem nativeAffineImmersionSectionsIso_natural {X : Scheme.{u}} {R S : CommRingCat.{u}}
    (j : Spec R ⟶ X) (k : Spec S ⟶ X) [IsOpenImmersion j] [IsOpenImmersion k]
    (h : k.opensRange ≤ j.opensRange) (f : Spec S ⟶ Spec R) (hf : f ≫ j = k) :
    X.presheaf.map (homOfLE h).op ≫ (nativeAffineImmersionSectionsIso k).hom =
      (nativeAffineImmersionSectionsIso j).hom ≫ nativeSpecMapRead f := by
  have hs : f ≫ j.isoOpensRange.hom = k.isoOpensRange.hom ≫ X.homOfLE h := by
    apply (cancel_mono j.opensRange.ι).mp
    simpa only [Category.assoc,Scheme.Hom.isoOpensRange_hom_ι,Scheme.homOfLE_ι] using hf
  exact nativeAffineOpenSectionsIso_natural h j.isoOpensRange k.isoOpensRange f hs

#print axioms nativeOpenTopIso_restriction
#print axioms nativeAffineOpenSectionsIso_natural
#print axioms nativeAffineImmersionSectionsIso_natural
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineOpenStructureSections
