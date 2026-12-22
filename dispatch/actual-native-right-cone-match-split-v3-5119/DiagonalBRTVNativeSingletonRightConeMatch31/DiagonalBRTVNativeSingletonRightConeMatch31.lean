import HigherReconstruction.DiagonalBRTVNativeSingletonRightConeBothHomotopies31
import HigherReconstruction.DiagonalBRTVNativeSizedRightMatchOfHomotopies31

/-! The exact represented two-cell cone in actual right-module H⁰.
Its forward Match arrow is the same closed Test comparison. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalNativeSizedRight31 NativeSizedDGRight31
universe u
variable {k : Type u} [Field k] {S : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k S} {X Y Z : S}

theorem Test.singletonRightCone_match31 (c : L.Test X Y Z) (hc : c.represents) :
    ∃ m : (sizedRightAllTable31 (singletonRightSource31 L)).Match
        (singletonRightCone31 c.f) (singletonRightRep31 L Z),
      m.f.val = c.singletonRightClosedCompare31 := by
  let C := singletonRightCone31 c.f
  let R := singletonRightRep31 L Z
  let e : (maps C R).X 0 := c.singletonRightClosedCompare31
  have he : (maps C R).d 0 e = 0 := closed_d c.singletonRightConeComparison31
  obtain ⟨g,hg,hR,hC⟩ := c.singletonRightCone_bothHomotopies31 hc
  exact ⟨sizedRightMatchOfHomotopies31 e he g hg hC hR,
    sizedRightMatchOfHomotopies_f31 e he g hg hC hR⟩

#print axioms Test.singletonRightCone_match31
end HigherReconstruction.PointRecovery.Morita.Table
end
