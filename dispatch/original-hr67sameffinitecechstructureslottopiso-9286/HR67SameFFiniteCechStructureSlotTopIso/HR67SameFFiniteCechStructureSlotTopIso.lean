import HigherReconstruction.HR67SameFFiniteCechStructureSlotComposition
import HigherReconstruction.HR67SameFOriginalOpenChartToBase

/-! The top-open sections of the literal sheaf-valued Čech slot
are sections on the very same original intersection in X. The
isomorphism is the actual open-immersion `ΓIso` followed only by
a retag of its target. Its unit is the original top restriction,
so the same marked f determines the base scalar on this slot. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable (X : Scheme.{u}) [CompactSpace X]
  (s : Finset (Fin (nativeSameFFiniteAffineSize X)))

private theorem nativeSameFCechOpenTopTarget {Y : Scheme.{u}} (V : Y.Opens) :
    V.ι.opensRange ⊓ (⊤ : Y.Opens) = V := by
  rw [Scheme.Opens.opensRange_ι, inf_top_eq]

def nativeSameFFiniteCechStructureSlotTopIso :
    let U := nativeSameFFiniteCechStructureSlotOpen X s
    Γ((U : Scheme), U.ι ⁻¹ᵁ (⊤ : X.Opens)) ≅ Γ(X, U) := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  exact (IsOpenImmersion.ΓIso U.ι (⊤ : X.Opens)) ≪≫
    X.presheaf.mapIso (eqToIso (congrArg op (nativeSameFCechOpenTopTarget U)))

theorem nativeSameFFiniteCechStructureSlotTopIso_app :
    let U := nativeSameFFiniteCechStructureSlotOpen X s
    U.ι.app (⊤ : X.Opens) ≫ (nativeSameFFiniteCechStructureSlotTopIso X s).hom =
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  let W : X.Opens := U.ι.opensRange ⊓ ⊤
  let G := IsOpenImmersion.ΓIso U.ι (⊤ : X.Opens)
  let j : op (⊤ : X.Opens) ⟶ op W := (homOfLE (inf_le_right : W ≤ ⊤)).op
  let k : op W ⟶ op U := eqToHom (congrArg op (nativeSameFCechOpenTopTarget U))
  let l : op (⊤ : X.Opens) ⟶ op U := (homOfLE (le_top : U ≤ ⊤)).op
  have hj : U.ι.app (⊤ : X.Opens) ≫ G.hom = X.presheaf.map j :=
    IsOpenImmersion.ΓIso_hom_map U.ι (⊤ : X.Opens)
  have hjk : j ≫ k = l := Subsingleton.elim _ _
  change U.ι.app (⊤ : X.Opens) ≫ (G.hom ≫ X.presheaf.map k) = X.presheaf.map l
  calc
    _ = (U.ι.app (⊤ : X.Opens) ≫ G.hom) ≫ X.presheaf.map k :=
      (Category.assoc (U.ι.app (⊤ : X.Opens)) G.hom (X.presheaf.map k)).symm
    _ = X.presheaf.map j ≫ X.presheaf.map k := congrArg (fun m => m ≫ X.presheaf.map k) hj
    _ = X.presheaf.map (j ≫ k) := (Functor.map_comp X.presheaf j k).symm
    _ = _ := congrArg (fun m => X.presheaf.map m) hjk

theorem nativeSameFFiniteCechStructureSlotTopIso_unit
    (x : chartRing (⊤ : X.Opens)) :
    let U := nativeSameFFiniteCechStructureSlotOpen X s
    let e : nativeStructureModule X ⟶ nativeSameFFiniteCechStructureSlot X s :=
      (nativeActualRelativeStructureUnit U.ι).toDirectImageHom
    (nativeSameFFiniteCechStructureSlotTopIso X s).hom.hom ((e.val.app (op (⊤ : X.Opens))).hom x) =
      nativeActualSectionsRestriction ⊤ U le_top (nativeStructureModule X) x := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  change (nativeSameFFiniteCechStructureSlotTopIso X s).hom.hom ((U.ι.app (⊤ : X.Opens)).hom x) =
    (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom x
  exact DFunLike.congr_fun
    (congrArg (fun m : Γ(X, (⊤ : X.Opens)) ⟶ Γ(X, U) => m.hom)
      (nativeSameFFiniteCechStructureSlotTopIso_app X s)) x

theorem nativeSameFFiniteCechStructureSlotTopIso_base
    {R : CommRingCat.{u}} (f : X ⟶ Spec R) (r : R) :
    let U := nativeSameFFiniteCechStructureSlotOpen X s
    let e : nativeStructureModule X ⟶ nativeSameFFiniteCechStructureSlot X s :=
      (nativeActualRelativeStructureUnit U.ι).toDirectImageHom
    (nativeSameFFiniteCechStructureSlotTopIso X s).hom.hom
      ((e.val.app (op (⊤ : X.Opens))).hom (nativeActualContractionGammaHom f r)) =
        (nativeSameFOpenChartScalarCat f U).hom r := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  have e := nativeSameFFiniteCechStructureSlotTopIso_unit X s (nativeActualContractionGammaHom f r)
  change (nativeSameFFiniteCechStructureSlotTopIso X s).hom.hom
    ((U.ι.app (⊤ : X.Opens)).hom (nativeActualContractionGammaHom f r)) =
      (nativeSameFOpenChartScalarCat f U).hom r
  rw [nativeSameFOpenChartScalarCat_hom f U]
  exact e

#print axioms nativeSameFFiniteCechStructureSlotTopIso
#print axioms nativeSameFFiniteCechStructureSlotTopIso_app
#print axioms nativeSameFFiniteCechStructureSlotTopIso_unit
#print axioms nativeSameFFiniteCechStructureSlotTopIso_base
end HigherReconstruction.D5ActualAffine
end
