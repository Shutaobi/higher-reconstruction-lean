import HigherReconstruction.HR67SameFFiniteStructureCechBaseSheafAugmentation
import HigherReconstruction.HR67SameFOriginalOpenChartToBase

/-! The numerator square for the actual augmentation of the same
contraction. Restrict a base scalar to W and use the original unit
and the corresponding open immersion. After the canonical ΓIso its
read is the original chart scalar restricted to that actual overlap.
No affineness, localization, or positive-degree claim is needed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}

theorem nativeSameFOriginalOpenBaseUnit_numeratorSquare (f : X ⟶ Spec R)
    (U : X.Opens) (V : (Spec R).Opens) :
    let W := f ⁻¹ᵁ V
    let Z := U.ι.opensRange ⊓ W
    let hz : Z ≤ U := (inf_le_left : Z ≤ U.ι.opensRange).trans (Scheme.Opens.opensRange_ι U).le
    ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) ≫
        ((U.ι ≫ f).app V ≫ (IsOpenImmersion.ΓIso U.ι W).hom) =
      nativeSameFOpenChartScalarCat f U ≫ X.presheaf.map (homOfLE hz).op := by
  let W := f ⁻¹ᵁ V
  let Z := U.ι.opensRange ⊓ W
  let hz : Z ≤ U := (inf_le_left : Z ≤ U.ι.opensRange).trans (Scheme.Opens.opensRange_ι U).le
  let i : op (⊤ : (Spec R).Opens) ⟶ op V := (homOfLE (le_top : V ≤ ⊤)).op
  let x : op (⊤ : X.Opens) ⟶ op W := (homOfLE (le_top : W ≤ ⊤)).op
  let y : op W ⟶ op Z := (homOfLE (inf_le_right : Z ≤ W)).op
  let p : op (⊤ : X.Opens) ⟶ op U := (homOfLE (le_top : U ≤ ⊤)).op
  let q : op U ⟶ op Z := (homOfLE hz).op
  let e := IsOpenImmersion.ΓIso U.ι W
  have hi : ((TopologicalSpace.Opens.map f.base).map i.unop).op = x := Subsingleton.elim _ _
  have hf := f.naturality i
  rw [hi] at hf
  change (Spec R).presheaf.map i ≫ f.app V = f.appTop ≫ X.presheaf.map x at hf
  have hu : U.ι.app W ≫ e.hom = X.presheaf.map y := IsOpenImmersion.ΓIso_hom_map U.ι W
  have hcomp : (U.ι ≫ f).app V = f.app V ≫ U.ι.app W := rfl
  have hpath : x ≫ y = p ≫ q := Subsingleton.elim _ _
  have hs : X.presheaf.map x ≫ X.presheaf.map y = X.presheaf.map p ≫ X.presheaf.map q := by
    calc
      _ = X.presheaf.map (x ≫ y) := (X.presheaf.map_comp x y).symm
      _ = X.presheaf.map (p ≫ q) := congrArg (fun t : op (⊤ : X.Opens) ⟶ op Z =>
        X.presheaf.map t) hpath
      _ = _ := X.presheaf.map_comp p q
  change ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map i) ≫
      ((U.ι ≫ f).app V ≫ e.hom) = nativeSameFOpenChartScalarCat f U ≫ X.presheaf.map q
  calc
    _ = (Scheme.ΓSpecIso R).inv ≫
        ((Spec R).presheaf.map i ≫ f.app V) ≫ (U.ι.app W ≫ e.hom) := by
      simp only [hcomp, Category.assoc]
    _ = (Scheme.ΓSpecIso R).inv ≫
        (f.appTop ≫ X.presheaf.map x) ≫ X.presheaf.map y := by rw [hf, hu]
    _ = ((Scheme.ΓSpecIso R).inv ≫ f.appTop) ≫
        (X.presheaf.map x ≫ X.presheaf.map y) := by simp only [Category.assoc]
    _ = ((Scheme.ΓSpecIso R).inv ≫ f.appTop) ≫
        (X.presheaf.map p ≫ X.presheaf.map q) := by rw [hs]
    _ = _ := by
      change ((Scheme.ΓSpecIso R).inv ≫ f.appTop) ≫
          (X.presheaf.map p ≫ X.presheaf.map q) =
        (((Scheme.ΓSpecIso R).inv ≫ f.appTop) ≫ X.presheaf.map p) ≫ X.presheaf.map q
      exact (Category.assoc _ _ _).symm

theorem nativeSameFFiniteStructureCechBaseSheafAugmentation_proj_numerator
    [CompactSpace X] (f : X ⟶ Spec R) (s : Intersection (nativeSameFFiniteAffineSize X) 0)
    (V : (Spec R).Opens) (r : R) :
    let F := nativeSameFActualModuleDirectImageFunctor f
    let U := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) s
    let W := f ⁻¹ᵁ V
    let Z := U.ι.opensRange ⊓ W
    let hz : Z ≤ U := (inf_le_left : Z ≤ U.ι.opensRange).trans (Scheme.Opens.opensRange_ι U).le
    let p := F.map (nativeSameFFiniteStructureCechSheafProj X 0 s)
    let u := nativeSameFFiniteStructureCechBaseSheafAugmentation f
    let b := ((Scheme.ΓSpecIso R).inv ≫
      (Spec R).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom r
    (IsOpenImmersion.ΓIso U.ι W).hom.hom ((p.val.app (op V)).hom ((u.val.app (op V)).hom b)) =
      (X.presheaf.map (homOfLE hz).op).hom ((nativeSameFOpenChartScalarCat f U).hom r) := by
  let U := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) s
  let W := f ⁻¹ᵁ V
  let Z := U.ι.opensRange ⊓ W
  let b := ((Scheme.ΓSpecIso R).inv ≫
    (Spec R).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom r
  have h₀ := congrArg
    (fun v : Γ((U : Scheme), U.ι ⁻¹ᵁ W) => (IsOpenImmersion.ΓIso U.ι W).hom.hom v)
    (nativeSameFFiniteStructureCechBaseSheafAugmentation_proj_app f s V b)
  have h₁ := congrArg (fun g : R ⟶ Γ(X, Z) => g.hom r)
    (nativeSameFOriginalOpenBaseUnit_numeratorSquare f U V)
  exact h₀.trans h₁

#print axioms nativeSameFOriginalOpenBaseUnit_numeratorSquare
#print axioms nativeSameFFiniteStructureCechBaseSheafAugmentation_proj_numerator
end HigherReconstruction.D5ActualAffine
end
