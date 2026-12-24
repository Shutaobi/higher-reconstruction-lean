import HigherReconstruction.HR67SameFOriginalStructureUnitBasis
import HigherReconstruction.HR67SameFGlobalStructureAppTopIso
import D5ActualModuleIsoOfSectionBijective
import D5ActualRelativeSectionUnitDirectImageHom
import D5ActualRelativeStructureUnitCanonical

/-! Complete the original degree-zero unit on the same f, without
a second sheaf-map isomorphism input. The full principal-localization
hypothesis is exactly Stacks 01P7 on the original source; the finite
and injective generic read and normality give the existing top iso.
Glue the actual local inverse sections on the genuine principal basis. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Height
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Spec R)

set_option maxHeartbeats 1500000 in
theorem originalStructureAppSurjectiveOfPrincipalLocalization78
    (topIso : IsIso f.appTop)
    (loc : NativeSameFOriginalFullPrincipalLocalization f)
    (V : (Spec R).Opens) :
    Function.Surjective (f.app V).hom := by
  classical
  intro y
  let U : NativeSameFPrincipalInside V → (Spec R).Opens := nativeSameFPrincipalInsideOpen
  let O := nativeStructureModule (Spec R)
  let P := nativeStructureModule X
  let p (i : NativeSameFPrincipalInside V) : f ⁻¹ᵁ U i ≤ f ⁻¹ᵁ V :=
    fun _ h => i.property h
  let a (i : NativeSameFPrincipalInside V) : chartSections (U i) O :=
    Classical.choose ((nativeSameFOriginalStructureApp_principal_bijective f topIso loc i.val).2
      (nativeActualSectionsRestriction (f ⁻¹ᵁ V) (f ⁻¹ᵁ U i) (p i) P y))
  have ha (i : NativeSameFPrincipalInside V) :
      (f.app (U i)).hom (a i) =
        nativeActualSectionsRestriction (f ⁻¹ᵁ V) (f ⁻¹ᵁ U i) (p i) P y :=
    Classical.choose_spec ((nativeSameFOriginalStructureApp_principal_bijective f topIso loc i.val).2
      (nativeActualSectionsRestriction (f ⁻¹ᵁ V) (f ⁻¹ᵁ U i) (p i) P y))
  have read (i : NativeSameFPrincipalInside V) (W : (Spec R).Opens) (h : W ≤ U i) :
      (f.app W).hom (nativeActualSectionsRestriction (U i) W h O (a i)) =
        nativeActualSectionsRestriction (f ⁻¹ᵁ V) (f ⁻¹ᵁ W)
          (fun _ hz => i.property (h hz)) P y := by
    let hh : f ⁻¹ᵁ W ≤ f ⁻¹ᵁ (U i) := fun _ hz => h hz
    calc
      _ = nativeActualSectionsRestriction (f ⁻¹ᵁ U i) (f ⁻¹ᵁ W) hh P
          ((f.app (U i)).hom (a i)) :=
        (nativeSameFOriginalStructureApp_restrict f (U i) W h hh (a i)).symm
      _ = nativeActualSectionsRestriction (f ⁻¹ᵁ U i) (f ⁻¹ᵁ W) hh P
          (nativeActualSectionsRestriction (f ⁻¹ᵁ V) (f ⁻¹ᵁ U i) (p i) P y) :=
        congrArg (fun z : chartSections (f ⁻¹ᵁ U i) P =>
          nativeActualSectionsRestriction (f ⁻¹ᵁ U i) (f ⁻¹ᵁ W) hh P z) (ha i)
      _ = _ := (nativeActualSectionsRestriction_comp_apply
        (f ⁻¹ᵁ V) (f ⁻¹ᵁ U i) (f ⁻¹ᵁ W) (p i) hh P y).symm
  have comp (i j : NativeSameFPrincipalInside V) :
      nativeActualSectionsRestriction (U i) (U i ⊓ U j) inf_le_left O (a i) =
      nativeActualSectionsRestriction (U j) (U i ⊓ U j) inf_le_right O (a j) := by
    apply nativeSameFOriginalStructureApp_injective f topIso loc (U i ⊓ U j)
    exact (read i (U i ⊓ U j) inf_le_left).trans (read j (U i ⊓ U j) inf_le_right).symm
  obtain ⟨z,hz,_⟩ := nativeActualModuleSections_glue_unique O U V
    (fun i => i.property) (le_of_eq (nativeSameFPrincipalInside_cover V).symm) a comp
  refine ⟨z,?_⟩
  refine nativeActualModuleSections_eq_of_restrictions P (fun i => f ⁻¹ᵁ U i)
    (f ⁻¹ᵁ V) p (le_of_eq (nativeSameFPrincipalInside_preimage_cover f V).symm) _ _ ?_
  intro i
  calc
    _ = (f.app (U i)).hom (nativeActualSectionsRestriction V (U i) i.property O z) :=
      nativeSameFOriginalStructureApp_restrict f V (U i) i.property (p i) z
    _ = (f.app (U i)).hom (a i) := congrArg (f.app (U i)).hom (hz i)
    _ = _ := ha i

set_option maxHeartbeats 1200000 in
/-- The canonical original structural unit is now an isomorphism, not an
independent assumption on the same given f. -/
theorem originalStructureUnitIsoOfSameBirationalData78
    [IsDomain R] [IsNoetherianRing R]
    (epsilon : Spec (NativeSameFFractionRing R) ⟶ X)
    (square : epsilon ≫ f = Spec.map (nativeSameFFractionMap R))
    (normal : Normal R)
    (finite : letI : Algebra R (NativeSameFGlobalSectionRing X) :=
      nativeSameFGlobalStructureAlgebra f
      Module.Finite R (NativeSameFGlobalSectionRing X))
    (generic : Function.Injective epsilon.appTop.hom)
    (loc : NativeSameFOriginalFullPrincipalLocalization f) :
    IsIso (nativeActualRelativeStructureUnit f).toDirectImageHom := by
  let topIso := nativeSameFGlobalStructureAppTop_isIso f epsilon square normal finite generic
  let g := (nativeActualRelativeStructureUnit f).toDirectImageHom
  have h (V : (Spec R).Opensᵒᵖ) : Function.Bijective
      (fun x : chartSections V.unop (nativeStructureModule (Spec R)) => g.val.app V x) := by
    change Function.Bijective (f.app V.unop).hom
    exact ⟨nativeSameFOriginalStructureApp_injective f topIso loc V.unop,
      originalStructureAppSurjectiveOfPrincipalLocalization78 f topIso loc V.unop⟩
  let e := nativeActualModuleIsoOfSectionBijective g h
  change IsIso e.hom
  infer_instance

#print axioms originalStructureAppSurjectiveOfPrincipalLocalization78
#print axioms originalStructureUnitIsoOfSameBirationalData78
end HigherReconstruction.D5ActualAffine
end
