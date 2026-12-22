import D5ActualAtlasSectionsGluing

/-! Glue the actual sections of a fixed sheaf on an actual finite cover,
retaining the chosen section on every chart. No endomorphism, projective
module or positive Čech acyclicity is substituted for the sheaf axiom. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {I : Type v}

theorem nativeActualGlobalSection_existsUnique_of_chartRestrictions
    (V : I → X.Opens) (cover : (⨆ a, V a) = ⊤)
    (L : X.Modules) (s : ∀ a, chartSections (V a) L)
    (agree : TopCat.Presheaf.IsCompatible L.val.presheaf V s) :
    ∃! x : chartSections (⊤ : X.Opens) L,
      ∀ a, nativeActualSectionsRestriction (⊤ : X.Opens) (V a) le_top L x = s a := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨L.val.presheaf, L.isSheaf⟩
  exact F.existsUnique_gluing' V ⊤ (fun a => homOfLE (le_top : V a ≤ ⊤))
    cover.ge s agree

#print axioms nativeActualGlobalSection_existsUnique_of_chartRestrictions
end HigherReconstruction.D5ActualAffine
end
