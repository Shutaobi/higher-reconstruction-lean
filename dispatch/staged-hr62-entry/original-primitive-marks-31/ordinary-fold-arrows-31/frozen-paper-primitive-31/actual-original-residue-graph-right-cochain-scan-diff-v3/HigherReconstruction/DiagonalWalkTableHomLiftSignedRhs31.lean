import HigherReconstruction.DiagonalWalkTableHomLiftSignedScan31

/-! The actual RHS starts with the literal empty prefix, whose lower
is the same empty prefix on the same label. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open TableHomLift31
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)
variable {x y : S} {r n : ℤ}

theorem homLiftTermsUp_rhs31 (f : TermsAt L r)
    (w : Walk (liftTable L) x y) (h : w.deg+r+1=n) :
    rhs (homLiftTermsUp31 L f) w h =
      componentEquiv (L.hom x y) n (rhs f (homLiftWalkDown31 L w)
        (by simpa only [homLiftWalkDown_deg31] using h)) := by
  rw [rhs,rhs,homLiftTermsUp_front31,homLiftTermsUp_scan31,map_add]
  rfl

#print axioms homLiftTermsUp_rhs31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
