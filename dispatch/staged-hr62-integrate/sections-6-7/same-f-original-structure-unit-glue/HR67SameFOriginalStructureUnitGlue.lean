import HigherReconstruction.HR67SameFOriginalStructureUnitBasis

/-! Glue inverses to the actual original structure morphism on principal
opens. Compatibility is forced by the same morphism's injectivity on
each overlap, and the final identity is checked on the actual preimage
cover. This is entirely ordinary degree zero. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}}

theorem nativeSameFOriginalStructureApp_surjective
    (f : X ⟶ Spec R) (topIso : IsIso f.appTop)
    (loc : NativeSameFOriginalFullPrincipalLocalization f) (V : (Spec R).Opens) :
    Function.Surjective (f.app V).hom := by
  let B := Spec R
  let I := NativeSameFPrincipalInside V
  let U : I → B.Opens := nativeSameFPrincipalInsideOpen
  let W := f ⁻¹ᵁ V
  let UX : I → X.Opens := fun i => f ⁻¹ᵁ (U i)
  let inc : ∀ i, U i ≤ V := fun i => i.property
  let incX : ∀ i, UX i ≤ W := fun i _ hz => inc i hz
  let O := nativeStructureModule B
  let OX := nativeStructureModule X
  intro z
  let zI (i : I) : Γ(X, UX i) := nativeActualSectionsRestriction W (UX i) (incX i) OX z
  let p (i : I) := (nativeSameFOriginalStructureApp_principal_bijective f topIso loc i.val).2 (zI i)
  let s (i : I) : Γ(B, U i) := Classical.choose (p i)
  have hs (i : I) : (f.app (U i)).hom (s i) = zI i := Classical.choose_spec (p i)
  have compat (i j : I) :
      nativeActualSectionsRestriction (U i) (U i ⊓ U j) inf_le_left O (s i) =
        nativeActualSectionsRestriction (U j) (U i ⊓ U j) inf_le_right O (s j) := by
    let P := U i ⊓ U j
    let PX := f ⁻¹ᵁ P
    let hi : P ≤ U i := inf_le_left
    let hj : P ≤ U j := inf_le_right
    let hiX : PX ≤ UX i := fun _ hz => hi hz
    let hjX : PX ≤ UX j := fun _ hz => hj hz
    apply nativeSameFOriginalStructureApp_injective f topIso loc P
    calc
      _ = nativeActualSectionsRestriction (UX i) PX hiX OX ((f.app (U i)).hom (s i)) :=
        (nativeSameFOriginalStructureApp_restrict f (U i) P hi hiX (s i)).symm
      _ = nativeActualSectionsRestriction (UX i) PX hiX OX (zI i) :=
        congrArg (fun w : Γ(X, UX i) => nativeActualSectionsRestriction (UX i) PX hiX OX w) (hs i)
      _ = nativeActualSectionsRestriction W PX (hiX.trans (incX i)) OX z :=
        (nativeActualSectionsRestriction_comp_apply W (UX i) PX (incX i) hiX OX z).symm
      _ = nativeActualSectionsRestriction W PX (hjX.trans (incX j)) OX z := rfl
      _ = nativeActualSectionsRestriction (UX j) PX hjX OX (zI j) :=
        nativeActualSectionsRestriction_comp_apply W (UX j) PX (incX j) hjX OX z
      _ = nativeActualSectionsRestriction (UX j) PX hjX OX ((f.app (U j)).hom (s j)) :=
        congrArg (fun w : Γ(X, UX j) => nativeActualSectionsRestriction (UX j) PX hjX OX w) (hs j).symm
      _ = _ := nativeSameFOriginalStructureApp_restrict f (U j) P hj hjX (s j)
  obtain ⟨v, hv, _⟩ := nativeActualModuleSections_glue_unique O U V inc
    (le_of_eq (nativeSameFPrincipalInside_cover V).symm) s compat
  refine ⟨v, ?_⟩
  refine nativeActualModuleSections_eq_of_restrictions OX UX W incX
    (le_of_eq (nativeSameFPrincipalInside_preimage_cover f V).symm) ((f.app V).hom v) z ?_
  intro i
  calc
    _ = (f.app (U i)).hom (nativeActualSectionsRestriction V (U i) (inc i) O v) :=
      nativeSameFOriginalStructureApp_restrict f V (U i) (inc i) (incX i) v
    _ = (f.app (U i)).hom (s i) := congrArg (fun w : Γ(B, U i) => (f.app (U i)).hom w) (hv i)
    _ = _ := hs i

theorem nativeSameFOriginalStructureApp_bijective
    (f : X ⟶ Spec R) (topIso : IsIso f.appTop)
    (loc : NativeSameFOriginalFullPrincipalLocalization f) (V : (Spec R).Opens) :
    Function.Bijective (f.app V).hom :=
  ⟨nativeSameFOriginalStructureApp_injective f topIso loc V,
    nativeSameFOriginalStructureApp_surjective f topIso loc V⟩

#print axioms nativeSameFOriginalStructureApp_surjective
#print axioms nativeSameFOriginalStructureApp_bijective
end HigherReconstruction.D5ActualAffine
end
