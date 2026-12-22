import HigherReconstruction.DiagonalWalkActualTensorUnitReads31
import HigherReconstruction.DiagonalWalkActualTensorHRestriction31

/-! The literal original tensor unit under the very same strict
restriction. Its construction, empty/positive readbacks and H-class
comparison are proved independently in UnitReads. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower DiagonalClasses
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} {F : L.Embedding M}
set_option maxHeartbeats 1430000
set_option synthInstance.maxHeartbeats 151000
theorem nativeHochActualTensorUnit_restrict31 (q : Total F) :
    onH (nativeHochActualTensorPull31 q) 0 (nativeHochActualTensorUnit31 M) =
      nativeHochActualTensorUnit31 L := by
  rw [← nativeHochActualTensorUnit_class31 M,← nativeHochActualTensorH_natural31 q,
    actualWalkUnit31_restrict F q,nativeHochActualTensorUnit_class31]

#print axioms nativeHochActualTensorUnit_restrict31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
