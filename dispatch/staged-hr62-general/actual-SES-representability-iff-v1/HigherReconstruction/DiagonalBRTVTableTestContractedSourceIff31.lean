import HigherReconstruction.DiagonalBRTVActualSESTargetArrowIso31
import HigherReconstruction.DiagonalBRTVTableTestPostTarget31
import HigherReconstruction.DiagonalBRTVSquare

/-! For an actually contracted source the fixed Test is represented
precisely when its own second arrow is invertible. This is a diagnostic,
not a claim that the second arrow of an arbitrary Test is invertible.
In particular inventing such a representation does not prove PV. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Test
open DiagonalTower (Quasi)
universe u v w
variable {k : Type u} [Field k] {O : Type w} {L : Table.{u,v,w} k O} {X Y Z : O}
variable (c : L.Test X Y Z)

theorem represents_of_targetInvertible_and_sourceIdentityBoundary31
    (ε : (L.hom X X).X (-1)) (he : (L.hom X X).d (-1) ε = L.id X)
    (hi : L.Invertible (degreeZero c.i)) : c.represents := by
  intro W
  apply ConeTransport.cancel_pre
    (actualConeTargetIn_quasi31 (post W c.f) (homAcyclic_of_identityBoundary31 (L:=L) W ε he))
  rw [c.check_comp_targetIn_eq_post31 W]
  exact post_quasi_of_invertible31 c.i hi W

theorem represents_iff_targetInvertible_of_sourceIdentityBoundary31
    (ε : (L.hom X X).X (-1)) (he : (L.hom X X).d (-1) ε = L.id X) :
    c.represents ↔ L.Invertible (degreeZero c.i) :=
  ⟨fun hc => c.secondInvertible_of_sourceIdentityBoundary31 hc ε he,
    c.represents_of_targetInvertible_and_sourceIdentityBoundary31 ε he⟩

#print axioms represents_of_targetInvertible_and_sourceIdentityBoundary31
#print axioms represents_iff_targetInvertible_of_sourceIdentityBoundary31
end HigherReconstruction.PointRecovery.Morita.Table.Test
end
