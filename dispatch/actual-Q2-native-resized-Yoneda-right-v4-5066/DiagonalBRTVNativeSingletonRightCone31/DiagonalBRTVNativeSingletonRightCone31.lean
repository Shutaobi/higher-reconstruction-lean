import HigherReconstruction.DiagonalBRTVNativeSingletonRightRep31
import HigherReconstruction.DiagonalBRTVTestRightGradedCone31

/-! The exact formal two-term right-module cone on representables.
A native Test supplies its natural comparison in all degrees, and
the already-defined native representation predicate is precisely
objectwise quasi-isomorphism of this actual comparison. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z : S}

def singletonRightCone31 (f : L.ZMap X Y 0) :
    ModuleR (singletonRightSource31 L) :=
  DiagonalRight.coneOf (singletonRightPost31 f)

def Test.singletonRightConeComparison31 (c : L.Test X Y Z) :
    Natural (singletonRightCone31 c.f) (singletonRightRep31 L Z) where
  atObj T := c.check T
  natural {U V} n q t e j x := by
    change (c.check U).app t (c.coneRightGraded31 e j x) =
      L.m e ((c.check V).app n x) j
    exact c.check_rightGraded31 e j x

theorem Test.singletonRightConeComparison_quasi_iff31 (c : L.Test X Y Z) :
    (c.singletonRightConeComparison31).QuasiIso ↔ c.represents := Iff.rfl

#print axioms singletonRightCone31
#print axioms Test.singletonRightConeComparison31
#print axioms Test.singletonRightConeComparison_quasi_iff31
end HigherReconstruction.PointRecovery.Morita.Table
end
