import D5ActualAtlasEndGlueWithinValue

/-! Gluing along the given atlas preserves additivity and the actual
structure sheaf's scalar restriction on every open. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {I : Type v}
variable (W₀ : X.Opens) (U : I → X.Opens) (cover : W₀ ≤ ⨆ i, U i) (T : X.Modules)
variable (P : ∀ i, AtlasLocalEnd T (U i))
variable (agree : ∀ i j, AtlasLocalEndsAgree (P i) (P j))

def nativeActualAtlasEnd_glueWithinLinear (W : X.Opens) (hW : W ≤ W₀) : Module.End (chartRing W) (chartSections W T) where
  toFun := nativeActualAtlasEnd_glueValueWithin W₀ U cover T P agree W hW
  map_add' x y := by
    apply nativeActualSection_eq_of_atlasReadsWithin W₀ U cover T W hW
    intro i
    simp only [map_add, nativeActualAtlasEnd_glueReadsWithin W₀ U cover T P agree W hW (x+y) i,
      nativeActualAtlasEnd_glueReadsWithin W₀ U cover T P agree W hW x i,
      nativeActualAtlasEnd_glueReadsWithin W₀ U cover T P agree W hW y i]
  map_smul' b x := by
    let F := nativeActualAtlasEnd_glueValueWithin W₀ U cover T P agree W hW
    change F (b • x) = b • F x
    apply nativeActualSection_eq_of_atlasReadsWithin W₀ U cover T W hW
    intro i
    let V := W ⊓ U i
    let arrow : op W ⟶ op V := (homOfLE inf_le_left).op
    let bV : chartRing V := X.ringCatSheaf.val.map arrow b
    let p : Module.End (chartRing V) (chartSections V T) := (P i).on V inf_le_right
    change T.val.map arrow (F (b • x)) = T.val.map arrow (b • F x)
    calc
      _ = p (T.val.map arrow (b • x)) :=
        nativeActualAtlasEnd_glueReadsWithin W₀ U cover T P agree W hW (b • x) i
      _ = p (bV • T.val.map arrow x) := congrArg p (T.val.map_smul arrow b x)
      _ = bV • p (T.val.map arrow x) := p.map_smul bV _
      _ = bV • T.val.map arrow (F x) :=
        congrArg (fun z : chartSections V T => bV • z)
          (nativeActualAtlasEnd_glueReadsWithin W₀ U cover T P agree W hW x i).symm
      _ = _ := (T.val.map_smul arrow b (F x)).symm

theorem nativeActualAtlasEnd_glueWithinLinear_apply (W : X.Opens) (hW : W ≤ W₀) (x : chartSections W T) :
    nativeActualAtlasEnd_glueWithinLinear W₀ U cover T P agree W hW x =
      nativeActualAtlasEnd_glueValueWithin W₀ U cover T P agree W hW x := rfl

#print axioms nativeActualAtlasEnd_glueWithinLinear
#print axioms nativeActualAtlasEnd_glueWithinLinear_apply
end HigherReconstruction.D5ActualAffine
end
