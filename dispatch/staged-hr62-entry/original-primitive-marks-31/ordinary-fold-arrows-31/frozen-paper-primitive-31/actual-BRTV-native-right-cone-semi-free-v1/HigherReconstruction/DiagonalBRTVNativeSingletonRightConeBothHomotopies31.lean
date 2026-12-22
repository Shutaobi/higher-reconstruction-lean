import HigherReconstruction.DiagonalBRTVNativeSingletonRightConeRightHomotopy31
import HigherReconstruction.DiagonalBRTVNativeSingletonRightConeDetect31

/-! The original represented two-cell cone comparison has both
actual degree-minus-one homotopies. In particular, this upgrades
quasi-isomorphism to homotopy equivalence only for this real
finite semi-free source and real representable target. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalNativeSizedRight31
universe u
variable {k : Type u} [Field k] {S : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k S} {X Y Z : S}

theorem Test.singletonRightCone_bothHomotopies31 (c : L.Test X Y Z) (hc : c.represents) :
    ∃ g : (maps (singletonRightRep31 L Z) (singletonRightCone31 c.f)).X 0,
      (maps (singletonRightRep31 L Z) (singletonRightCone31 c.f)).d 0 g = 0 ∧
      (∃ H : (maps (singletonRightRep31 L Z) (singletonRightRep31 L Z)).X (-1),
        (maps (singletonRightRep31 L Z) (singletonRightRep31 L Z)).d (-1) H =
          times (zero_add (0:ℤ)) c.singletonRightClosedCompare31 g - one (singletonRightRep31 L Z)) ∧
      (∃ K : (maps (singletonRightCone31 c.f) (singletonRightCone31 c.f)).X (-1),
        (maps (singletonRightCone31 c.f) (singletonRightCone31 c.f)).d (-1) K =
          times (zero_add (0:ℤ)) g c.singletonRightClosedCompare31 - one (singletonRightCone31 c.f)) := by
  let C := singletonRightCone31 c.f
  let R := singletonRightRep31 L Z
  let q : Natural C R := c.singletonRightConeComparison31
  have hq : q.QuasiIso := c.singletonRightConeComparison_quasi_iff31.mpr hc
  let e : (maps C R).X 0 := closedMap q
  have he : (maps C R).d 0 e = 0 := closed_d q
  obtain ⟨g,hg,H,hH⟩ := c.singletonRightCone_rightHomotopy31 hc
  change (maps R R).d (-1) H = times (zero_add (0:ℤ)) e g - one R at hH
  let F : (maps C C).X 0 := times (zero_add (0:ℤ)) g e - one C
  let B : (maps C R).X (-1) := times (add_zero (-1)) H e
  have hOne : (maps C C).d 0 (one C) = 0 := closed_d (Natural.id C)
  have hF : (maps C C).d 0 F = 0 := by
    dsimp only [F]
    rw [map_sub,times_closed _ hg he,hOne,sub_zero]
  have hB : (maps C R).d (-1) B = times (zero_add (0:ℤ)) e F := by
    calc
      (maps C R).d (-1) B = times (zero_add (0:ℤ)) ((maps R R).d (-1) H) e := by
        change (maps C R).d (-1) (times (add_zero (-1)) H e) = _
        rw [times_d,he,times_zero,DiagonalNativeSizedRight31.twist_zero,add_zero]
      _ = times (zero_add (0:ℤ)) (times (zero_add (0:ℤ)) e g) e - e := by
        rw [hH,sub_times,one_times]
      _ = times (zero_add (0:ℤ)) e F := by
        rw [times_assoc (zero_add (0:ℤ)) (zero_add (0:ℤ)) (zero_add (0:ℤ))
          (zero_add (0:ℤ))]
        dsimp only [F]
        rw [times_sub,times_one]
  refine ⟨g,hg,⟨H,hH⟩,?_⟩
  exact singletonRightCone_postBoundary_detect31 q hq F hF B hB

#print axioms Test.singletonRightCone_bothHomotopies31
end HigherReconstruction.PointRecovery.Morita.Table
end
