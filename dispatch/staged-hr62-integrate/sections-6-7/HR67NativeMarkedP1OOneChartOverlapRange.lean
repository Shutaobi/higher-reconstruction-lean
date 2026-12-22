import HROriginalKMMarkedP1Native
import HROriginalKMNativePullbackRange

/-! In the actual marked standard-chart intersection, the right
preimage of an open in the left chart lands in exactly the right
overlap; the dual statement uses the original left overlap.
This is the geometric range condition for the local section
isomorphisms used in trivializing the positive gluing. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (R : Type u) [CommRing R]

theorem nativeSameFMarkedP1OOneRightPreimage_leOverlap (W : (markedP1 R).Opens)
    (hW : W ≤ (lineInclude R false).opensRange) :
    (lineInclude R true ⁻¹ᵁ W) ≤ (lineRight R).opensRange := by
  letI : IsOpenImmersion (lineInclude R false) := lineInclude_isOpen R false
  have h : Set.range (lineRight R).base =
      (lineInclude R true).base ⁻¹' Set.range (lineInclude R false).base :=
    nativePullback_range (lineChart_pair R).flip
  intro x hx
  change (lineInclude R true).base x ∈ (W : Set (markedP1 R)) at hx
  have hx' : (lineInclude R true).base x ∈ Set.range (lineInclude R false).base := hW hx
  change x ∈ Set.range (lineRight R).base
  rw [h]
  exact hx'

theorem nativeSameFMarkedP1OOneLeftPreimage_leOverlap (W : (markedP1 R).Opens)
    (hW : W ≤ (lineInclude R true).opensRange) :
    (lineInclude R false ⁻¹ᵁ W) ≤ (lineLeft R).opensRange := by
  letI : IsOpenImmersion (lineInclude R true) := lineInclude_isOpen R true
  have h : Set.range (lineLeft R).base =
      (lineInclude R false).base ⁻¹' Set.range (lineInclude R true).base :=
    nativePullback_range (lineChart_pair R)
  intro x hx
  change (lineInclude R false).base x ∈ (W : Set (markedP1 R)) at hx
  have hx' : (lineInclude R false).base x ∈ Set.range (lineInclude R true).base := hW hx
  change x ∈ Set.range (lineLeft R).base
  rw [h]
  exact hx'

#print axioms nativeSameFMarkedP1OOneRightPreimage_leOverlap
#print axioms nativeSameFMarkedP1OOneLeftPreimage_leOverlap
end HigherReconstruction.D5ActualAffine
end
