import HROriginalKMRawAmbientFiveFactorGlobal
import HROriginalKMRawAmbientFivePairRange
import HROriginalKMMarkedP1ChartRange
import HROriginalKMNativePullbackRange

/-! The actual selected five-factor standard affine open has inverse
image exactly the originally glued raw chart, on every scheme point.
Both directions use the true pair pullback and the already established
exact switched-coordinate domain, not another presumed ambient. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
open HROriginalKMMarkedP1 HROriginalRawAmbientFiveFlip
open HROriginalKMRawOriginalBaseOverlap HROriginalKMOriginalRawAmbientOpenRanges
open HROriginalKMOriginalRawAmbientGlue HROriginalKMOriginalRawAmbientDescriptors
open AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange
universe u
variable (K : Type u) [Field K]
local instance rawProductChartWhole : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

theorem rawAmbientToLine_chart_point (a b : RawOriginalProjectiveFrame)
    (x : rawAmbientAffineSpec K) (j : Option (Fin 4)) :
    (rawAmbientToLine K j).base ((literalOriginalRawAmbientIncl K a).base x) ∈
        Set.range (lineInclude (HROriginalWireBase.Raw K) (frameMarks b j)).base ↔
      frameMarks a j = frameMarks b j ∨ x ∈ PrimeSpectrum.basicOpen (ambientMarkedSlot K j) := by
  rw [← Scheme.comp_base_apply, rawAmbientToLine_on_chart]
  change (lineTestChart (originalRawAmbientBaseRead K) (ambientMarkedSlot K j) ≫
      lineInclude (HROriginalWireBase.Raw K) (frameMarks a j)).base x ∈ _ ↔ _
  rw [Scheme.comp_base_apply]
  exact lineTestChart_in_chart (originalRawAmbientBaseRead K) (ambientMarkedSlot K j)
    (frameMarks a j) (frameMarks b j) x

theorem rawAmbientToLine_productChart_exactRange (b : RawOriginalProjectiveFrame) (x : literalOriginalRawAmbient K) :
    x ∈ Set.range (literalOriginalRawAmbientIncl K b).base ↔
      ∀ j, (rawAmbientToLine K j).base x ∈
        Set.range (lineInclude (HROriginalWireBase.Raw K) (frameMarks b j)).base := by
  obtain ⟨a, p, rfl⟩ := literalOriginalRawAmbientCover K x
  letI := literalOriginalRawAmbientIncl_open K b
  have h := nativePullback_range (literalOriginalRawAmbientPairPullback K a b)
  have hmem : p ∈ Set.range (originalRawAmbientPairIncl K a b).base ↔
      (literalOriginalRawAmbientIncl K a).base p ∈ Set.range (literalOriginalRawAmbientIncl K b).base := by
    rw [h]
    rfl
  rw [← hmem, literalOriginalAmbientPair_range_slots]
  constructor
  · intro hslots j
    exact (rawAmbientToLine_chart_point K a b p j).mpr (hslots j)
  · intro hslots j
    exact (rawAmbientToLine_chart_point K a b p j).mp (hslots j)

#print axioms rawAmbientToLine_chart_point
#print axioms rawAmbientToLine_productChart_exactRange

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
