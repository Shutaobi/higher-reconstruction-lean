import D5ActualOriginalSixCechFromAffineUnits
import D5ActualRelativePullbackUnitInclusion

/-! The marked free unit of the actual iterated bundle is the
image of the very same original unit under the two section maps.
Only the specified original η's are used, not a completed equalizer. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5OriginalSixTwoStage_globalInclusionUnit_reads
    (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
    (T₂ : (originalSixCompletedGlued K c i hi).Modules)
    (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
    (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
    (j₀ : nativeStructureModule (literalSixChartScheme K) ⟶ T₀) :
    let W₀ : (literalSixChartScheme K).Opens := ⊤
    let W₁ : (originalSixArcGlued K c).Opens := ⊤
    let W₂ : (originalSixCompletedGlued K c i hi).Opens := ⊤
    let j₁ := η₁.pulledUnitInclusion j₀
    (η₂.pulledUnitInclusion j₁).val.app (op W₂) (1 : chartRing W₂) =
      η₂.nat.app (op W₁) (η₁.nat.app (op W₀) (j₀.val.app (op W₀) (1 : chartRing W₀))) := by
  let W₀ : (literalSixChartScheme K).Opens := ⊤
  let W₁ : (originalSixArcGlued K c).Opens := ⊤
  let j₁ := η₁.pulledUnitInclusion j₀
  exact (η₂.pulledUnitInclusion_reads_one j₁ W₁).trans
    (congrArg (fun x : chartSections W₁ T₁ => η₂.nat.app (op W₁) x)
      (η₁.pulledUnitInclusion_reads_one j₀ W₀))

#print axioms nativeD5OriginalSixTwoStage_globalInclusionUnit_reads
end HigherReconstruction.D5ActualAffine
end
