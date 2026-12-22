import HigherReconstruction.HR67SameFOriginalFullPrincipalUnit
import D5ActualModuleSectionsGluing
import D5ActualStructureModuleFiniteProjective

/-! The principal bases and restriction square for the actual morphism
of structure sheaves. The principal unit is the checked full inverse-
image result, not its projection to one Čech chart. The equality of
arbitrary sections follows by sheaf separation on this basis. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}}

abbrev NativeSameFPrincipalInside (V : (Spec R).Opens) :=
  {a : R // PrimeSpectrum.basicOpen a ≤ V}

abbrev nativeSameFPrincipalInsideOpen {V : (Spec R).Opens}
    (i : NativeSameFPrincipalInside V) : (Spec R).Opens :=
  PrimeSpectrum.basicOpen i.val

theorem nativeSameFPrincipalInside_cover (V : (Spec R).Opens) :
    (⨆ i : NativeSameFPrincipalInside V, nativeSameFPrincipalInsideOpen i) = V := by
  refine le_antisymm (iSup_le fun i => i.property) ?_
  intro x hx
  obtain ⟨_, ⟨a, rfl⟩, ha, hs⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).exists_subset_of_mem_open hx V.isOpen
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨a, hs⟩, ha⟩

theorem nativeSameFPrincipalInside_preimage_cover (f : X ⟶ Spec R) (V : (Spec R).Opens) :
    (⨆ i : NativeSameFPrincipalInside V, f ⁻¹ᵁ (nativeSameFPrincipalInsideOpen i)) = f ⁻¹ᵁ V := by
  refine le_antisymm (iSup_le fun i _ h => i.property h) ?_
  intro x hx
  have h : f.base x ∈ (⨆ i : NativeSameFPrincipalInside V, nativeSameFPrincipalInsideOpen i) :=
    (nativeSameFPrincipalInside_cover V).symm ▸ (show f.base x ∈ V from hx)
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩

theorem nativeSameFOriginalStructureApp_restrict (f : X ⟶ Spec R)
    (V U : (Spec R).Opens) (h : U ≤ V) (hh : f ⁻¹ᵁ U ≤ f ⁻¹ᵁ V)
    (z : Γ(Spec R, V)) :
    nativeActualSectionsRestriction (f ⁻¹ᵁ V) (f ⁻¹ᵁ U) hh (nativeStructureModule X)
        ((f.app V).hom z) =
      (f.app U).hom (nativeActualSectionsRestriction V U h (nativeStructureModule (Spec R)) z) := by
  let i : op V ⟶ op U := (homOfLE h).op
  let j : op (f ⁻¹ᵁ V) ⟶ op (f ⁻¹ᵁ U) := (homOfLE hh).op
  have hji : ((TopologicalSpace.Opens.map f.base).map i.unop).op = j := Subsingleton.elim _ _
  have hn := f.naturality i
  rw [hji] at hn
  exact (congrArg (fun v : Γ(Spec R, V) ⟶ Γ(X, f ⁻¹ᵁ U) => v.hom z) hn).symm

/-- The exact ordinary localization input of Stacks 01P7 on this f. -/
abbrev NativeSameFOriginalFullPrincipalLocalization (f : X ⟶ Spec R) : Prop :=
  ∀ a : R,
    let V : (Spec R).Opens := PrimeSpectrum.basicOpen a
    let W := f ⁻¹ᵁ V
    let res : Γ(X, ⊤) ⟶ Γ(X, W) := X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
    letI : Algebra Γ(X, ⊤) Γ(X, W) := res.hom.toAlgebra
    IsLocalization.Away (((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom a) Γ(X, W)

theorem nativeSameFOriginalStructureApp_principal_bijective
    (f : X ⟶ Spec R) (topIso : IsIso f.appTop)
    (loc : NativeSameFOriginalFullPrincipalLocalization f) (a : R) :
    Function.Bijective (f.app (PrimeSpectrum.basicOpen a)).hom := by
  letI := nativeSameFOriginalPrincipalUnit_app_isIso f topIso a (loc a)
  exact ConcreteCategory.bijective_of_isIso (C := CommRingCat) (f.app (PrimeSpectrum.basicOpen a))

theorem nativeSameFOriginalStructureApp_injective
    (f : X ⟶ Spec R) (topIso : IsIso f.appTop)
    (loc : NativeSameFOriginalFullPrincipalLocalization f) (V : (Spec R).Opens) :
    Function.Injective (f.app V).hom := by
  let U : NativeSameFPrincipalInside V → (Spec R).Opens := nativeSameFPrincipalInsideOpen
  intro x y h
  refine nativeActualModuleSections_eq_of_restrictions (nativeStructureModule (Spec R)) U V
    (fun i => i.property) (le_of_eq (nativeSameFPrincipalInside_cover V).symm) x y ?_
  intro i
  let hU : U i ≤ V := i.property
  let hX : f ⁻¹ᵁ (U i) ≤ f ⁻¹ᵁ V := fun _ hz => hU hz
  apply (nativeSameFOriginalStructureApp_principal_bijective f topIso loc i.val).1
  calc
    _ = nativeActualSectionsRestriction (f ⁻¹ᵁ V) (f ⁻¹ᵁ (U i)) hX
        (nativeStructureModule X) ((f.app V).hom x) :=
      (nativeSameFOriginalStructureApp_restrict f V (U i) hU hX x).symm
    _ = nativeActualSectionsRestriction (f ⁻¹ᵁ V) (f ⁻¹ᵁ (U i)) hX
        (nativeStructureModule X) ((f.app V).hom y) :=
      congrArg (fun z : Γ(X, f ⁻¹ᵁ V) => nativeActualSectionsRestriction
        (f ⁻¹ᵁ V) (f ⁻¹ᵁ (U i)) hX (nativeStructureModule X) z) h
    _ = _ := nativeSameFOriginalStructureApp_restrict f V (U i) hU hX y

#print axioms nativeSameFPrincipalInside_cover
#print axioms nativeSameFPrincipalInside_preimage_cover
#print axioms nativeSameFOriginalStructureApp_restrict
#print axioms nativeSameFOriginalStructureApp_injective
end HigherReconstruction.D5ActualAffine
end
