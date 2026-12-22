import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoNativeBoundary31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoSixNeighborhoodCover31

/-! Six relatively open neighborhoods really cover the complement of
the literal original interior, not just a chosen zero-locus. The two
compact/coordinate identifications are on the same exact ARRTW
carrier. This is still only the topological cover entering Stokes. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

theorem cf31COneTwoOriginalSixCover_boundary31 :
    {w : cf31ARRTWOpenEllipsoidClosure31 0 2 |
      w.val ∉ Set.range (cf31ARRTWOpenEllipsoid31 (b:=0) (m:=2))} ⊆
        cf31COneTwoOriginalSixNeighborhoodUnion31 := by
  intro w hw
  exact cf31COneTwoOriginalZeroHeightOrGap_cover31 w ((cf31COneTwoNativeBoundary_coordinates31 w).mp hw)

#print axioms cf31COneTwoOriginalSixCover_boundary31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
