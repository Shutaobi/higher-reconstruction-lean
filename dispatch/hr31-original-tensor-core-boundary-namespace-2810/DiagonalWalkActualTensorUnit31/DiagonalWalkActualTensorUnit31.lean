import HigherReconstruction.DiagonalWalkActualTensorUnitReads31
import HigherReconstruction.DiagonalWalkActualTensorHRestrictCore31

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
theorem nativeHochActualTensorUnitCycles_restrict31 (q : Total F) :
    nativeHochActualTensorPullCycles31 q 0 (nativeHochActualTensorUnitCycle31 M) =
      nativeHochActualTensorUnitCycle31 L := by
  apply Subtype.ext
  let E := nativeHochActualTensorLinear31 M 0
  let I := nativeHochActualTensorLinear31 L 0
  change I (actualWalkPull31 q 0 (E.symm (E (actualWalkCycle31 (actualWalkUnitCycle31 M)).val))) =
    I (actualWalkCycle31 (actualWalkUnitCycle31 L)).val
  rw [E.symm_apply_apply]
  have hu := actualWalkUnitCycle31_restrict F q
  have hc := congrArg Subtype.val (actualWalkPullCycles31_literal q (actualWalkUnitCycle31 M))
  rw [hu] at hc
  exact congrArg I hc

theorem nativeHochActualTensorUnit_restrict31 (q : Total F) :
    nativeHochActualTensorPullH31 q 0 (nativeHochActualTensorUnit31 M) =
      nativeHochActualTensorUnit31 L := by
  change nativeHochActualTensorPullH31 q 0
      (cls (nativeHochActualTensorCochain31 M) 0 (nativeHochActualTensorUnitCycle31 M)) =
    cls (nativeHochActualTensorCochain31 L) 0 (nativeHochActualTensorUnitCycle31 L)
  rw [nativeHochActualTensorPullH_cls31,nativeHochActualTensorUnitCycles_restrict31]

#print axioms nativeHochActualTensorUnitCycles_restrict31
#print axioms nativeHochActualTensorUnit_restrict31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
