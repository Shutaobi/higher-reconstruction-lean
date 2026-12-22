import HigherReconstruction.DiagonalWalkNativeOrdinaryLowenTensorRestriction31
import HigherReconstruction.DiagonalWalkActualTensorUnit31

/-! This is the exact original marked unit: the change of convention
fixes its representative on the same complete tensor family.
The actual strict restriction is unchanged, also on that cycle. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights DiagonalTower DiagonalClasses
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} {F : L.Embedding M}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

theorem nativeOrdinaryLowenTensorUnit_val31 (L : Table.{u,max u v,w} k S) :
    (onCycles (nativeOrdinaryLowenTensorChain31 L) 0 (nativeHochActualTensorUnitCycle31 L)).val =
      (nativeHochActualTensorUnitCycle31 L).val := by
  change nativeHochTensorArityGauge31 L 0 (nativeHochActualTensorUnitCycle31 L).val =
    (nativeHochActualTensorUnitCycle31 L).val
  funext x y s
  apply nativeHochTensor_ext31 s
  intro a
  rw [nativeHochTensorArityGauge_pure31]
  cases s with
  | nil => rfl
  | cons p s =>
      obtain ⟨b,u⟩ := a
      rw [nativeHochActualTensorUnit_positive31 s u b]
      simp [twist]

theorem nativeOrdinaryLowenTensorUnit_H31 (L : Table.{u,max u v,w} k S) :
    onH (nativeOrdinaryLowenTensorChain31 L) 0 (nativeHochActualTensorUnit31 L) =
      cls (nativeOrdinaryLowenTensorCochain31 L) 0
        (onCycles (nativeOrdinaryLowenTensorChain31 L) 0 (nativeHochActualTensorUnitCycle31 L)) :=
  onH_cls (nativeOrdinaryLowenTensorChain31 L) (nativeHochActualTensorUnitCycle31 L)

theorem nativeOrdinaryLowenTensorUnit_pull_val31 (q : Total F) :
    (nativeHochActualTensorPull31 q).app 0
      (onCycles (nativeOrdinaryLowenTensorChain31 M) 0 (nativeHochActualTensorUnitCycle31 M)).val =
      (onCycles (nativeOrdinaryLowenTensorChain31 L) 0 (nativeHochActualTensorUnitCycle31 L)).val := by
  rw [nativeOrdinaryLowenTensorUnit_val31 M,nativeOrdinaryLowenTensorUnit_val31 L]
  exact congrArg Subtype.val (nativeHochActualTensorUnitCycles_restrict31 q)

#print axioms nativeOrdinaryLowenTensorUnit_val31
#print axioms nativeOrdinaryLowenTensorUnit_H31
#print axioms nativeOrdinaryLowenTensorUnit_pull_val31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
