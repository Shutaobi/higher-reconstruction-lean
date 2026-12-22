import D5ActualOriginalOldBXSourceDense
import D5ActualOriginalOldWireDomain

/-! Exact birational-window data on the independently printed old
graph and its original Wire. It is one and the same two-cut Spec
on both sides of the verified identity pullback. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
open HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalOldWire_same_birational_window :
    IsOpenImmersion (originalOldWireBXLiftIndependent K) ∧
    IsOpenImmersion (originalOldWireBXOpen K) ∧
    DenseRange (originalOldWireBXLiftIndependent K).base ∧
    DenseRange (originalOldWireBXOpen K).base ∧
    IsPullback (originalOldWireBXLiftIndependent K) (𝟙 _)
      (independentOldRawWireProjection K) (originalOldWireBXOpen K) := by
  letI : IsDomain (HROriginalWireBase.Surface K) := HROriginalWireBase.originalOldWire_isDomain K
  exact ⟨originalOldWireBXLiftIndependent_isOpen K, originalOldWireBXOpen_isOpen K,
    originalOldWireBXLiftIndependent_denseRange K, originalOldWireBXOpen_denseRange K,
    originalOldWireBX_independent_isPullback K⟩

theorem originalOldWire_actual_generic_isPullback :
    letI : IsDomain (HROriginalWireBase.Surface K) := HROriginalWireBase.originalOldWire_isDomain K
    IsPullback (originalOldWireGenericLift K) (𝟙 _) (independentOldRawWireProjection K)
      (originalOldWireGenericMap K) := by
  letI : IsDomain (HROriginalWireBase.Surface K) := HROriginalWireBase.originalOldWire_isDomain K
  exact originalOldWireGeneric_isPullback K

#print axioms originalOldWire_same_birational_window
#print axioms originalOldWire_actual_generic_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end
