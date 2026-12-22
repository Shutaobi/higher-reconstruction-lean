import D5ActualKMSpinPlusWallMixedV2PivotLeg
import HROriginalKMSecondSixPairPullbacks

/-! The two actual affine spin-plus legs agree as scheme arrows on
the literal reciprocal source D(u·P_uH), through the checked genuine
sixth/V₂ original pair, and not merely on residue field points. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalFirstRefinement HROriginalSecondPivotCommon HROriginalSecondSixthGlue HROriginalSecondSixPairPullbacks
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusWallOriginalMixedLegs_agree :
    (Spec.map (CommRingCat.ofHom (actualKMSpinPlusWallUOpenToMixed K)) ≫
      Spec.map (CommRingCat.ofHom (actualKMSpinPlusWallOriginalUSixthRead K))) ≫
        literalSixChartIncl K none =
    (Spec.map (CommRingCat.ofHom (actualKMSpinPlusWallVLineToMixed K)) ≫
      Spec.map (CommRingCat.ofHom (actualKMSpinPlusWallPivotRead K))) ≫
        literalSixChartIncl K (some (2 : Fin 5)) := by
  let d := Spec.map (CommRingCat.ofHom (actualKMSpinPlusWallMixedOldVRead K))
  have hu : Spec.map (CommRingCat.ofHom (actualKMSpinPlusWallUOpenToMixed K)) ≫
      Spec.map (CommRingCat.ofHom (actualKMSpinPlusWallOriginalUSixthRead K)) =
      d ≫ oldVDenseUToPu K := by
    calc
      _ = Spec.map (CommRingCat.ofHom (actualKMSpinPlusWallOriginalUSixthToMixed K)) := by
        simp only [actualKMSpinPlusWallOriginalUSixthToMixed, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      _ = _ := (actualKMSpinPlusWallMixedOldVRead_sixth_arrow K).symm
  have hp : oldVDenseUToPu K ≫ literalSixChartIncl K none =
      commonToPivot K 2 ≫ literalSixChartIncl K (some (2 : Fin 5)) :=
    (literalSixPairPullback K none (some 2)).w
  calc
    _ = (d ≫ oldVDenseUToPu K) ≫ literalSixChartIncl K none :=
      congrArg (fun a => a ≫ literalSixChartIncl K none) hu
    _ = (d ≫ commonToPivot K 2) ≫ literalSixChartIncl K (some (2 : Fin 5)) := by
      simpa only [Category.assoc] using congrArg (fun a => d ≫ a) hp
    _ = _ := congrArg (fun a => a ≫ literalSixChartIncl K (some (2 : Fin 5)))
      (actualKMSpinPlusWallMixedOldVRead_V2_arrow K)

#print axioms actualKMSpinPlusWallOriginalMixedLegs_agree
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
