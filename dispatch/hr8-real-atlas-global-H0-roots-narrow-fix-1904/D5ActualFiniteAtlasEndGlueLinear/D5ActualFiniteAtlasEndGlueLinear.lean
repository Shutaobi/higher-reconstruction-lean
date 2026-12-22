import D5ActualFiniteAtlasEndGlueValue

/-! Gluing along the given atlas preserves additivity and the actual
structure sheaf's scalar restriction on every open. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {I : Type v}
variable (U : I → X.Opens) (cover : (⨆ i, U i) = ⊤) (T : X.Modules)
variable (P : ∀ i, AtlasLocalEnd T (U i))
variable (agree : ∀ i j, AtlasLocalEndsAgree (P i) (P j))

def nativeActualAtlasEnd_glueLinear (W : X.Opens) : Module.End (chartRing W) (chartSections W T) where
  toFun := nativeActualAtlasEnd_glueValue U cover T P agree W
  map_add' x y := by
    apply nativeActualSection_eq_of_atlasReads U cover T W
    intro i
    simp only [map_add, nativeActualAtlasEnd_glueValue_reads U cover T P agree W (x+y) i,
      nativeActualAtlasEnd_glueValue_reads U cover T P agree W x i,
      nativeActualAtlasEnd_glueValue_reads U cover T P agree W y i]
  map_smul' b x := by
    let F := nativeActualAtlasEnd_glueValue U cover T P agree W
    change F (b • x) = b • F x
    apply nativeActualSection_eq_of_atlasReads U cover T W
    intro i
    let V := W ⊓ U i
    let arrow : op W ⟶ op V := (homOfLE inf_le_left).op
    let bV : chartRing V := X.ringCatSheaf.val.map arrow b
    let p : Module.End (chartRing V) (chartSections V T) := (P i).on V inf_le_right
    change T.val.map arrow (F (b • x)) = T.val.map arrow (b • F x)
    calc
      _ = p (T.val.map arrow (b • x)) :=
        nativeActualAtlasEnd_glueValue_reads U cover T P agree W (b • x) i
      _ = p (bV • T.val.map arrow x) := congrArg p (T.val.map_smul arrow b x)
      _ = bV • p (T.val.map arrow x) := p.map_smul bV _
      _ = bV • T.val.map arrow (F x) :=
        congrArg (fun z : chartSections V T => bV • z)
          (nativeActualAtlasEnd_glueValue_reads U cover T P agree W x i).symm
      _ = _ := (T.val.map_smul arrow b (F x)).symm

theorem nativeActualAtlasEnd_glueLinear_apply (W : X.Opens) (x : chartSections W T) :
    nativeActualAtlasEnd_glueLinear U cover T P agree W x =
      nativeActualAtlasEnd_glueValue U cover T P agree W x := rfl

#print axioms nativeActualAtlasEnd_glueLinear
#print axioms nativeActualAtlasEnd_glueLinear_apply
end HigherReconstruction.D5ActualAffine
end
