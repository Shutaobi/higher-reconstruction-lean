import HigherReconstruction.DiagonalBRTVTableHomLiftPreForward31
import HigherReconstruction.DiagonalBRTVMarkedSplitCone31

/-! The exact same five strict cone matrix identities lift by
ULift on the original generators, without new compatibility axioms. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S} {X Y Z : S}
variable {c : L.Test X Y Z}

def upSplitCone31 (d : Table.SplitConeMatrix31 c) : Table.SplitConeMatrix31 (upTest31 c) where
  p := ULift.up d.p
  q := ULift.up d.q
  pi := congrArg ULift.up d.pi
  pj := congrArg ULift.up d.pj
  qi := congrArg ULift.up d.qi
  qj := congrArg ULift.up d.qj
  split := congrArg ULift.up d.split

#print axioms upSplitCone31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
