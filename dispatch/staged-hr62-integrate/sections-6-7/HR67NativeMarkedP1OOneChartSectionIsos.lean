import HigherReconstruction.HR67NativeMarkedP1OOneChartOverlapRange

/-! Over an open of one actual standard chart, the same-side
structure pullback and opposite-side overlap restriction are
isomorphisms of the genuine section rings. No stalk or local
freeness conclusion for the globally glued module is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (R : Type u) [CommRing R]

theorem nativeSameFMarkedP1OOneLeftChart_sectionIsos (W : (markedP1 R).Opens)
    (hW : W ≤ (lineInclude R false).opensRange) :
    IsIso ((lineInclude R false).app W) ∧
      IsIso ((lineRight R).app (lineInclude R true ⁻¹ᵁ W)) := by
  letI : IsOpenImmersion (lineInclude R false) := lineInclude_isOpen R false
  exact ⟨(lineInclude R false).isIso_app W hW,
    (lineRight R).isIso_app (lineInclude R true ⁻¹ᵁ W)
      (nativeSameFMarkedP1OOneRightPreimage_leOverlap R W hW)⟩

theorem nativeSameFMarkedP1OOneRightChart_sectionIsos (W : (markedP1 R).Opens)
    (hW : W ≤ (lineInclude R true).opensRange) :
    IsIso ((lineInclude R true).app W) ∧
      IsIso ((lineLeft R).app (lineInclude R false ⁻¹ᵁ W)) := by
  letI : IsOpenImmersion (lineInclude R true) := lineInclude_isOpen R true
  exact ⟨(lineInclude R true).isIso_app W hW,
    (lineLeft R).isIso_app (lineInclude R false ⁻¹ᵁ W)
      (nativeSameFMarkedP1OOneLeftPreimage_leOverlap R W hW)⟩

#print axioms nativeSameFMarkedP1OOneLeftChart_sectionIsos
#print axioms nativeSameFMarkedP1OOneRightChart_sectionIsos
end HigherReconstruction.D5ActualAffine
end
