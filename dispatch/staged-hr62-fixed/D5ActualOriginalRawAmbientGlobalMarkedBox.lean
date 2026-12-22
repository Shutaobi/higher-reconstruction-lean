import D5ActualOriginalRawAmbientPairMarkedBox
import HROriginalKMNativePullbackRange

/-! The pullback of a product box along the five literal original
line projections is the range of the original ambient chart. This
uses the original pair square and the original chart cover. -/
open AlgebraicGeometry CategoryTheory
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor

open HROriginalKMMarkedP1 HROriginalKMOriginalRawAmbientGlue
open HROriginalKMOriginalRawAmbientOpenRanges HROriginalKMOriginalRawAmbientDescriptors
open HROriginalRawAmbientFiveFlip
open AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange

universe u
variable (K : Type u) [Field K]

theorem literalOriginalRawAmbient_range_eq_markedProductBox (b : RawOriginalProjectiveFrame) :
    Set.range (literalOriginalRawAmbientIncl K b).base =
      {y : literalOriginalRawAmbient K | ∀ j : Option (Fin 4),
        (rawAmbientToLine K j).base y ∈
          Set.range (lineInclude (HROriginalWireBase.Raw K) (frameMarks b j)).base} := by
  ext y
  obtain ⟨a, p, rfl⟩ := literalOriginalRawAmbientCover K y
  change (literalOriginalRawAmbientIncl K a).base p ∈
      Set.range (literalOriginalRawAmbientIncl K b).base ↔
    ∀ j : Option (Fin 4), (rawAmbientToLine K j).base
      ((literalOriginalRawAmbientIncl K a).base p) ∈
        Set.range (lineInclude (HROriginalWireBase.Raw K) (frameMarks b j)).base
  letI : IsOpenImmersion (literalOriginalRawAmbientIncl K b) :=
    literalOriginalRawAmbientIncl_open K b
  have hpair : p ∈ Set.range (originalRawAmbientPairIncl K a b).base ↔
      (literalOriginalRawAmbientIncl K a).base p ∈
        Set.range (literalOriginalRawAmbientIncl K b).base :=
    Iff.of_eq (congrArg (fun U : Set (rawAmbientAffineSpec K) => p ∈ U)
      (nativePullback_range (literalOriginalRawAmbientPairPullback K a b)))
  have hproj (j : Option (Fin 4)) :
      (rawAmbientToLine K j).base ((literalOriginalRawAmbientIncl K a).base p) =
        (rawChartToLine K a j).base p := by
    rw [← Scheme.comp_base_apply, rawAmbientToLine_on_chart]
  constructor
  · intro hy j
    rw [hproj j]
    exact (rawAmbientPairIncl_range_iff_markedProductBox K a b p).mp (hpair.mpr hy) j
  · intro h
    apply hpair.mp
    apply (rawAmbientPairIncl_range_iff_markedProductBox K a b p).mpr
    intro j
    rw [← hproj j]
    exact h j

#print axioms literalOriginalRawAmbient_range_eq_markedProductBox

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
end
