import D5ActualAtlasChartPrincipalBasis
import D5ActualAtlasEndGlueValue
import D5ActualSectionEndExistsLocalizedOpen

/-! Matching the actions on the top sections of a true affine overlap
forces agreement on all its original subopens. The unique extensions
are the genuine same-T localization maps for each of its principal
subopens, not separately chosen End or module models. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}}

theorem nativeActualAtlasLocalEnd_eq_of_chartTopRead
    (j : Spec A ⟶ X) [IsOpenImmersion j] (T : X.Modules)
    (P Q : AtlasLocalEnd T j.opensRange)
    (S : A → Submonoid (X.presheaf.obj (op j.opensRange)))
    (ringLoc : ∀ a : A,
      let h := nativeActualChartBasicOpen_le j a
      letI : Algebra (X.presheaf.obj (op j.opensRange))
          (X.presheaf.obj (op (nativeActualChartBasicOpen j a))) :=
        (X.presheaf.map (homOfLE h).op).hom.toAlgebra
      IsLocalization (S a) (X.presheaf.obj (op (nativeActualChartBasicOpen j a))))
    (modLoc : ∀ a : A,
      let V := nativeActualChartBasicOpen j a
      let h := nativeActualChartBasicOpen_le j a
      letI : Module (X.presheaf.obj (op j.opensRange)) (chartSections V T) :=
        nativeActualSectionModule j.opensRange V h T
      IsLocalizedModule (S a)
        (show chartSections j.opensRange T →ₗ[X.presheaf.obj (op j.opensRange)] chartSections V T from
          nativeActualSectionsRestriction j.opensRange V h T))
    (same : P.on j.opensRange le_rfl = Q.on j.opensRange le_rfl)
    (W : X.Opens) (hw : W ≤ j.opensRange) : P.on W hw = Q.on W hw := by
  have basic (a : A) : P.on (nativeActualChartBasicOpen j a) (nativeActualChartBasicOpen_le j a) =
      Q.on (nativeActualChartBasicOpen j a) (nativeActualChartBasicOpen_le j a) := by
    let V := nativeActualChartBasicOpen j a
    let h := nativeActualChartBasicOpen_le j a
    obtain ⟨_, _, unique⟩ := nativeActualSectionEnd_existsUnique_on_localizedOpen
      j.opensRange V h T (S a) (ringLoc a) (modLoc a) (P.on j.opensRange le_rfl)
    refine (unique _ (fun x => P.natural j.opensRange V h le_rfl x)).trans ((unique _ ?_).symm)
    intro x
    rw [same]
    exact Q.natural j.opensRange V h le_rfl x
  apply LinearMap.ext
  intro x
  apply nativeActualSection_eq_of_chartBasicReads j W hw T
  intro i
  rw [← P.natural W (nativeActualChartBasicOpen j i.val) i.property hw x,
    ← Q.natural W (nativeActualChartBasicOpen j i.val) i.property hw x]
  exact LinearMap.congr_fun (basic i.val) _

#print axioms nativeActualAtlasLocalEnd_eq_of_chartTopRead
end HigherReconstruction.D5ActualAffine
end
