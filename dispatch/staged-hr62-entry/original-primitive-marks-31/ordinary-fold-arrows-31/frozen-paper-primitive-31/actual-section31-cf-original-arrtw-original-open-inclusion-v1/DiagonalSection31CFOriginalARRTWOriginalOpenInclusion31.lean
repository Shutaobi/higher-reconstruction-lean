import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenOrbitEllipsoid31
import Mathlib.Topology.Constructions

/-! Literal inclusion of the original positive-affine chamber in the
same all-retained-subsets closure. Density is a consequence of the
actual range equality, not of a new ambient compactification. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWOriginalOpenInclusion31 (q : cf31OriginalOpenOrbit b n) :
    cf31ARRTWOpenEllipsoidClosure31 b n :=
  ⟨cf31ARRTWOpenOrbitEllipsoid31 q, by
    change cf31ARRTWOpenOrbitEllipsoid31 q ∈
      closure (Set.range (cf31ARRTWOpenEllipsoid31 (b := b) (m := n)))
    rw [← cf31ARRTWOpenOrbitEllipsoid_range31]
    exact subset_closure ⟨q,rfl⟩⟩

theorem cf31ARRTWOriginalOpenInclusion_dense31 :
    DenseRange (cf31ARRTWOriginalOpenInclusion31 (b := b) (n := n)) := by
  intro w
  apply closure_subtype.mpr
  have h : (Subtype.val : cf31ARRTWOpenEllipsoidClosure31 b n → CF31ARRTWEllipsoidProduct31 b n) ''
        Set.range (cf31ARRTWOriginalOpenInclusion31 (b := b) (n := n)) =
      Set.range (cf31ARRTWOpenOrbitEllipsoid31 (b := b) (n := n)) := by
    rw [← Set.range_comp]
    rfl
  rw [h,cf31ARRTWOpenOrbitEllipsoid_range31]
  exact w.property

#print axioms cf31ARRTWOriginalOpenInclusion_dense31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
