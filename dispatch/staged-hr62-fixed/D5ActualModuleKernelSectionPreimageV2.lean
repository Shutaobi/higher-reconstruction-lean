import D5ActualModuleEvaluationFreeSectionArrow

/-! A section killed by an ordinary module morphism lifts to the
actual categorical kernel. This is preservation of an equalizer
by evaluation on that same open, not preservation of epis. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u

variable {X : Scheme.{u}} {M N : X.Modules}

theorem nativeActualModuleKernel_sectionPreimage (g : M ⟶ N)
    (V : X.Opensᵒᵖ) (x : chartSections V.unop M) (hx : g.val.app V x = 0) :
    ∃ y : chartSections V.unop (kernel g), (kernel.ι g).val.app V y = x := by
  let E := SheafOfModules.evaluation.{u} X.ringCatSheaf V
  let R := X.ringCatSheaf.val.obj V
  let a : ModuleCat.of R R ⟶ E.obj M := nativeActualModuleEvaluationFreeSectionArrow M V x
  have az : a ≫ E.map g = a ≫ E.map (0 : M ⟶ N) := by
    apply ConcreteCategory.hom_ext
    intro r
    change g.val.app V (r • x) = 0
    rw [map_smul, hx, smul_zero]
  let L := isLimitOfHasEqualizerOfPreservesLimit E g (0 : M ⟶ N)
  let A := Fork.ofι a az
  let b : ModuleCat.of R R ⟶ E.obj (kernel g) := L.lift A
  have hb : b ≫ E.map (kernel.ι g) = a := L.fac A WalkingParallelPair.zero
  refine ⟨b (1 : R), ?_⟩
  exact (congrArg (fun j : ModuleCat.of R R ⟶ E.obj M => j (1 : R)) hb).trans (one_smul R x)

#print axioms nativeActualModuleKernel_sectionPreimage
end HigherReconstruction.D5ActualAffine
end
