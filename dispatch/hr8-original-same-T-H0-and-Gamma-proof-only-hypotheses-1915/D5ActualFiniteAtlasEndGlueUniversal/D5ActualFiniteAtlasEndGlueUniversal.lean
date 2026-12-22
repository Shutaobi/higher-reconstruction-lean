import D5ActualFiniteAtlasEndGlueNatural

/-! Degree-zero Čech gluing for the given same sheaf on its actual
atlas, from actual local maps on every subopen and their agreement on
all overlaps. No higher cohomology or positive vanishing is inferred. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {I : Type v}
variable (U : I → X.Opens) (cover : (⨆ i, U i) = ⊤) (T : X.Modules)

include cover in
theorem nativeActualAtlas_sheafEnd_separated (f g : T ⟶ T)
    (agree : ∀ (i : I) (W : X.Opens), W ≤ U i → ∀ x : chartSections W T,
      evalLinear W T f x = evalLinear W T g x) : f = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W'
  apply ConcreteCategory.hom_ext
  intro x
  let W : X.Opens := unop W'
  change evalLinear W T f x = evalLinear W T g x
  apply nativeActualSection_eq_of_atlasReads U cover T W
  intro i
  rw [← evalLinear_restrict W (W ⊓ U i) inf_le_left T f,
    ← evalLinear_restrict W (W ⊓ U i) inf_le_left T g]
  exact agree i (W ⊓ U i) inf_le_right _

variable (P : ∀ i, AtlasLocalEnd T (U i))
variable (agree : ∀ i j, AtlasLocalEndsAgree (P i) (P j))

theorem nativeActualAtlasEnd_gluedSheaf_restrict
    (i : I) (W : X.Opens) (h : W ≤ U i) (x : chartSections W T) :
    evalLinear W T (nativeActualAtlasEnd_gluedSheaf U cover T P agree) x = (P i).on W h x := by
  have hc : W ≤ (W ⊓ U i) ⊔ (W ⊓ U i) := (le_inf le_rfl h).trans le_sup_left
  have read : T.val.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op
        (evalLinear W T (nativeActualAtlasEnd_gluedSheaf U cover T P agree) x) =
      T.val.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op ((P i).on W h x) := by
    rw [nativeActualAtlasEnd_gluedSheaf_eval]
    exact (nativeActualAtlasEnd_glueValue_reads U cover T P agree W x i).trans
      ((P i).natural W (W ⊓ U i) inf_le_left h x)
  exact actualSection_eq_of_twoOpenRestrictions (W ⊓ U i) (W ⊓ U i) W
    inf_le_left inf_le_left hc T _ _ read read

include cover agree in
theorem nativeActualAtlasEnd_existsUnique_sheafEnd :
    ∃! f : T ⟶ T, ∀ (i : I) (W : X.Opens) (h : W ≤ U i) (x : chartSections W T),
      evalLinear W T f x = (P i).on W h x := by
  refine ⟨nativeActualAtlasEnd_gluedSheaf U cover T P agree,
    nativeActualAtlasEnd_gluedSheaf_restrict U cover T P agree, ?_⟩
  intro f hf
  apply nativeActualAtlas_sheafEnd_separated U cover T
  intro i W h x
  exact (hf i W h x).trans (nativeActualAtlasEnd_gluedSheaf_restrict U cover T P agree i W h x).symm

#print axioms nativeActualAtlas_sheafEnd_separated
#print axioms nativeActualAtlasEnd_gluedSheaf_restrict
#print axioms nativeActualAtlasEnd_existsUnique_sheafEnd
end HigherReconstruction.D5ActualAffine
end
