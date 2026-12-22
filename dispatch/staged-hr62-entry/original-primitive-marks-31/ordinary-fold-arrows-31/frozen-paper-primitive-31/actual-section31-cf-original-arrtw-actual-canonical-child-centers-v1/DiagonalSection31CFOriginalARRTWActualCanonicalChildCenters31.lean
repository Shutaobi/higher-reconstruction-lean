import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalMaximalChildFibre31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWNativeChartRatioCenter31
import Batteries.Tactic.OpenPrivate

/-! Distinct native sibling centers at a canonical chart center
are not an extra assumption. They are different actual equality
fibres in the same original parent, including terminal leaves. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open private cf31ARRTWChildCenterIn_constant31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWNativeChartRatioCenter31

variable {b n : ℕ}

theorem cf31ARRTWActualCanonicalChildCenters_ne31
    (w : CF31ARRTWEllipsoidProduct31 b n) (P : CF31ARRTWRetainedSubset31 b n)
    (C D : Finset (CFDoubleLabels31 b n))
    (hC : C ∈ cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w) P.val)
    (hD : D ∈ cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w) P.val)
    (i j : ↥P.val) (hi : C = cf31ARRTWCollisionChild31 w P i) (hj : D = cf31ARRTWCollisionChild31 w P j)
    (hne : (w P).val i ≠ (w P).val j) :
    cf31ARRTWChildCenterIn31 P C (cf31ARRTWOriginalChildren_proper31 _ _ _ hC).2.1 w ≠
      cf31ARRTWChildCenterIn31 P D (cf31ARRTWOriginalChildren_proper31 _ _ _ hD).2.1 w := by
  have center (S : Finset (CFDoubleLabels31 b n)) (hSP : S ⊆ P.val)
      (l : ↥P.val) (hS : S = cf31ARRTWCollisionChild31 w P l) :
      cf31ARRTWChildCenterIn31 P S hSP w = (w P).val l := by
    have hNonempty : S.Nonempty :=
      ⟨l.val,hS.symm ▸ (cf31ARRTWCollisionChild_mem31 w P l l).mpr rfl⟩
    exact cf31ARRTWChildCenterIn_constant31 P S hSP hNonempty w ((w P).val l)
      (fun x => (cf31ARRTWCollisionChild_mem31 w P l ⟨x.val,hSP x.property⟩).mp (hS ▸ x.property))
  rw [center C _ i hi,center D _ j hj]
  exact hne

#print axioms cf31ARRTWActualCanonicalChildCenters_ne31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
