import D5ActualPublishedClosedFibreNamedWindowsCoverWithin
import D5ActualModuleSectionsGluing

/-! Faithfulness of actual restriction for sheaf morphisms on the
literal old and nonreduced fibre six covers. The proof tests the
restrictions on every intersection with an ambient open. It does
not infer faithfulness from just six top section tests, nor install
any new object of the category of sheaves of modules. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas
open HigherReconstruction.D5ActualAffine
universe u

private theorem kappaNamedWindows_hom_ext
    {X : Scheme.{u}} {M N : X.Modules}
    (C : Option (Fin 5) → X.Opens)
    (cover : ∀ V : X.Opens, V ≤ ⨆ a, V ⊓ C a)
    {f g : M ⟶ N}
    (read : ∀ (a : Option (Fin 5)) (V : X.Opens), V ≤ C a →
      f.val.app (op V) = g.val.app (op V)) : f = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V₀
  apply ConcreteCategory.hom_ext
  intro x
  let V := V₀.unop
  let W (a : Option (Fin 5)) := V ⊓ C a
  let l (a : Option (Fin 5)) : W a ≤ V := inf_le_left
  change f.val.app (op V) x = g.val.app (op V) x
  apply nativeActualModuleSections_eq_of_restrictions N W V l (cover V)
  intro a
  let m : op V ⟶ op (W a) := (homOfLE (l a)).op
  let y : chartSections (W a) M := nativeActualSectionsRestriction V (W a) (l a) M x
  calc
    _ = f.val.app (op (W a)) y := (PresheafOfModules.naturality_apply f.val m x).symm
    _ = g.val.app (op (W a)) y :=
      congrArg (fun p => p y) (read a (W a) inf_le_right)
    _ = _ := PresheafOfModules.naturality_apply g.val m x

variable (K : Type u) [Field K] [CharZero K]

theorem actualOldKappaSixWindows_hom_ext
    {M N : (independentOldRawScheme K).Modules} {f g : M ⟶ N}
    (read : ∀ (a : Option (Fin 5)) (V : (independentOldRawScheme K).Opens),
      V ≤ actualOldKappaChartWindow K a → f.val.app (op V) = g.val.app (op V)) : f = g :=
  kappaNamedWindows_hom_ext (actualOldKappaChartWindow K) (actualOldKappaSixWindows_cover_within K) read

variable (c i : K) (hi : i ^ 2 = -1)

theorem actualPublishedKappaSixWindows_hom_ext
    {M N : (publishedCompletedFieldFibre K c i hi (residue c)).Modules} {f g : M ⟶ N}
    (read : ∀ (a : Option (Fin 5)) (V : (publishedCompletedFieldFibre K c i hi (residue c)).Opens),
      V ≤ publishedClosedFibreFiniteOpen K c i hi {a} →
      f.val.app (op V) = g.val.app (op V)) : f = g :=
  kappaNamedWindows_hom_ext (fun a => publishedClosedFibreFiniteOpen K c i hi {a})
    (actualPublishedKappaSixWindows_cover_within K c i hi) read

#print axioms actualOldKappaSixWindows_hom_ext
#print axioms actualPublishedKappaSixWindows_hom_ext
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
