import HigherReconstruction.HR67SameFFiniteStructureCechBaseAugmentationNumerator

/-! Read the original base-sheaf augmentation on every actual base open
and at every section, not just sections coming from the affine base ring.
The original inclusion's ΓIso is followed by the identity of the two
tags for its range. The result is Mathlib's actual restriction of f.app. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}

def nativeSameFOriginalOpenBaseUnitRangeRead (f : X ⟶ Spec R) (U : X.Opens)
    (V : (Spec R).Opens) :
    Γ((U : Scheme), U.ι ⁻¹ᵁ (f ⁻¹ᵁ V)) ⟶ Γ(X, U ⊓ (f ⁻¹ᵁ V)) := by
  let W := f ⁻¹ᵁ V
  let Z := U.ι.opensRange ⊓ W
  let T := U ⊓ W
  let i : op Z ⟶ op T := (homOfLE
    (inf_le_inf (Scheme.Opens.opensRange_ι U).ge le_rfl : T ≤ Z)).op
  exact (IsOpenImmersion.ΓIso U.ι W).hom ≫ X.presheaf.map i

theorem nativeSameFOriginalOpenBaseUnitRangeRead_appLE (f : X ⟶ Spec R)
    (U : X.Opens) (V : (Spec R).Opens) :
    (U.ι ≫ f).app V ≫ nativeSameFOriginalOpenBaseUnitRangeRead f U V =
      f.appLE V (U ⊓ (f ⁻¹ᵁ V)) inf_le_right := by
  let W := f ⁻¹ᵁ V
  let Z := U.ι.opensRange ⊓ W
  let T := U ⊓ W
  let i : op Z ⟶ op T := (homOfLE
    (inf_le_inf (Scheme.Opens.opensRange_ι U).ge le_rfl : T ≤ Z)).op
  let e := IsOpenImmersion.ΓIso U.ι W
  change (f.app V ≫ U.ι.app W) ≫ (e.hom ≫ X.presheaf.map i) =
    f.appLE V T inf_le_right
  calc
    _ = (f.app V ≫ (U.ι.app W ≫ e.hom)) ≫ X.presheaf.map i := by
      simp only [Category.assoc]
    _ = f.appLE V Z (inf_le_right : Z ≤ W) ≫ X.presheaf.map i := by
      change (f.app V ≫ (U.ι.app W ≫ (IsOpenImmersion.ΓIso U.ι W).hom)) ≫
          X.presheaf.map i =
        (f.app V ≫ X.presheaf.map (homOfLE (inf_le_right : Z ≤ W)).op) ≫
          X.presheaf.map i
      rw [IsOpenImmersion.ΓIso_hom_map U.ι W]
    _ = _ := f.appLE_map (inf_le_right : Z ≤ W) i

theorem nativeSameFOriginalOpenBaseUnit_numerator_appLE (f : X ⟶ Spec R)
    (U : X.Opens) (V : (Spec R).Opens) :
    let T := U ⊓ (f ⁻¹ᵁ V)
    ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) ≫
        f.appLE V T inf_le_right =
      nativeSameFOpenChartScalarCat f U ≫
        X.presheaf.map (homOfLE (inf_le_left : T ≤ U)).op := by
  let W := f ⁻¹ᵁ V
  let Z := U.ι.opensRange ⊓ W
  let T := U ⊓ W
  let p : op U ⟶ op T := (homOfLE (inf_le_left : T ≤ U)).op
  let q : op U ⟶ op Z := (homOfLE
    ((inf_le_left : Z ≤ U.ι.opensRange).trans (Scheme.Opens.opensRange_ι U).le)).op
  let i : op Z ⟶ op T := (homOfLE
    (inf_le_inf (Scheme.Opens.opensRange_ι U).ge le_rfl : T ≤ Z)).op
  let e := IsOpenImmersion.ΓIso U.ι W
  let b : R ⟶ Γ(Spec R, V) :=
    (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
  change b ≫ f.appLE V T inf_le_right =
    nativeSameFOpenChartScalarCat f U ≫ X.presheaf.map p
  have hread : ((U.ι ≫ f).app V ≫ e.hom) ≫ X.presheaf.map i =
      f.appLE V T inf_le_right := by
    have h := nativeSameFOriginalOpenBaseUnitRangeRead_appLE f U V
    change (U.ι ≫ f).app V ≫ (e.hom ≫ X.presheaf.map i) =
      f.appLE V T inf_le_right at h
    exact (Category.assoc _ _ _).trans h
  have hnum : b ≫ ((U.ι ≫ f).app V ≫ e.hom) =
      nativeSameFOpenChartScalarCat f U ≫ X.presheaf.map q :=
    nativeSameFOriginalOpenBaseUnit_numeratorSquare f U V
  have hthin : X.presheaf.map q ≫ X.presheaf.map i = X.presheaf.map p :=
    (X.presheaf.map_comp q i).symm.trans
      (congrArg (fun t : op U ⟶ op T => X.presheaf.map t) (Subsingleton.elim _ _))
  calc
    _ = b ≫ (((U.ι ≫ f).app V ≫ e.hom) ≫ X.presheaf.map i) :=
      congrArg (fun t : Γ(Spec R, V) ⟶ Γ(X, T) => b ≫ t) hread.symm
    _ = (b ≫ ((U.ι ≫ f).app V ≫ e.hom)) ≫ X.presheaf.map i :=
      (Category.assoc _ _ _).symm
    _ = (nativeSameFOpenChartScalarCat f U ≫ X.presheaf.map q) ≫ X.presheaf.map i := by
      rw [hnum]
    _ = nativeSameFOpenChartScalarCat f U ≫ (X.presheaf.map q ≫ X.presheaf.map i) :=
      Category.assoc _ _ _
    _ = _ := congrArg (fun t : Γ(X, U) ⟶ Γ(X, T) =>
      nativeSameFOpenChartScalarCat f U ≫ t) hthin

theorem nativeSameFFiniteStructureCechBaseSheafAugmentation_proj_appLE
    [CompactSpace X] (f : X ⟶ Spec R) (s : Intersection (nativeSameFFiniteAffineSize X) 0)
    (V : (Spec R).Opens) (b : Γ(Spec R, V)) :
    let F := nativeSameFActualModuleDirectImageFunctor f
    let U := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) s
    let W := f ⁻¹ᵁ V
    let p := F.map (nativeSameFFiniteStructureCechSheafProj X 0 s)
    let u := nativeSameFFiniteStructureCechBaseSheafAugmentation f
    (nativeSameFOriginalOpenBaseUnitRangeRead f U V).hom
        ((p.val.app (op V)).hom ((u.val.app (op V)).hom b)) =
      (f.appLE V (U ⊓ W) inf_le_right).hom b := by
  let U := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) s
  let W := f ⁻¹ᵁ V
  have h₀ := congrArg
    (fun v : Γ((U : Scheme), U.ι ⁻¹ᵁ W) =>
      (nativeSameFOriginalOpenBaseUnitRangeRead f U V).hom v)
    (nativeSameFFiniteStructureCechBaseSheafAugmentation_proj_app f s V b)
  have h₁ := congrArg (fun k : Γ(Spec R, V) ⟶ Γ(X, U ⊓ W) => k.hom b)
    (nativeSameFOriginalOpenBaseUnitRangeRead_appLE f U V)
  exact h₀.trans h₁

#print axioms nativeSameFOriginalOpenBaseUnitRangeRead_appLE
#print axioms nativeSameFOriginalOpenBaseUnit_numerator_appLE
#print axioms nativeSameFFiniteStructureCechBaseSheafAugmentation_proj_appLE
end HigherReconstruction.D5ActualAffine
end
