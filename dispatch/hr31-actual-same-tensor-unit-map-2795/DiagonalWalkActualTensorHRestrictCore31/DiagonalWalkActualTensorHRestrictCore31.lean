import HigherReconstruction.DiagonalWalkActualTensorH31
import HigherReconstruction.DiagonalWalkActualHRestriction31

/-! Transport exactly the established strict original cochain map
through the actual tensor cochain isomorphisms. The ordinary pure-map
readback is a separate check, not an alternate definition. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalClasses DiagonalTower
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} {F : L.Embedding M}
variable (q : Total F) {r : ℤ}
set_option maxHeartbeats 1520000
set_option synthInstance.maxHeartbeats 156000

def nativeHochActualTensorPull31 :
    Chain (nativeHochActualTensorCochain31 M) (nativeHochActualTensorCochain31 L) where
  app r := (nativeHochActualTensorLinear31 L r).toLinearMap.comp
    ((actualWalkPull31 q r).comp (nativeHochActualTensorLinear31 M r).symm.toLinearMap)
  comm r f := by
    let E := nativeHochActualTensorLinear31 M r
    let E' := nativeHochActualTensorLinear31 M (r+1)
    let I := nativeHochActualTensorLinear31 L r
    let I' := nativeHochActualTensorLinear31 L (r+1)
    let a := E.symm f
    have h₀ : E a=f := E.apply_symm_apply f
    have h₁ : E'.symm ((nativeHochActualTensorCochain31 M).d r f)=(actualWalkHochschild31 M).d r a := by
      apply E'.injective
      calc
        _ = (nativeHochActualTensorCochain31 M).d r f := E'.apply_symm_apply _
        _ = (nativeHochActualTensorCochain31 M).d r (E a) :=
          congrArg ((nativeHochActualTensorCochain31 M).d r) h₀.symm
        _ = _ := nativeHochActualTensor_comm31 r a
    change (nativeHochActualTensorCochain31 L).d r (I (actualWalkPull31 q r a)) =
      I' (actualWalkPull31 q (r+1) (E'.symm ((nativeHochActualTensorCochain31 M).d r f)))
    exact (nativeHochActualTensor_comm31 r (actualWalkPull31 q r a)).trans
      (congrArg I' ((actualWalkPull31_comm q r a).trans
        (congrArg (actualWalkPull31 q (r+1)) h₁.symm)))

theorem nativeHochActualTensorH_natural31 (a : H (actualWalkHochschild31 M) r) :
    nativeHochActualTensorH31 L r (actualWalkPullH31 q r a) =
      onH (nativeHochActualTensorPull31 q) r (nativeHochActualTensorH31 M r a) := by
  obtain ⟨c,rfl⟩ := actualWalkClass31_surjective a
  rw [actualWalkPullH31_literal,nativeHochActualTensorH_class31,nativeHochActualTensorH_class31,onH_cls]
  apply congrArg (cls (nativeHochActualTensorCochain31 L) r)
  apply Subtype.ext
  let E := nativeHochActualTensorLinear31 M r
  let I := nativeHochActualTensorLinear31 L r
  change I (actualWalkCycle31 (Cycle.restrict q c)).val=
    I (actualWalkPull31 q r (E.symm (E (actualWalkCycle31 c).val)))
  rw [E.symm_apply_apply]
  exact congrArg I ((congrArg Subtype.val (actualWalkPullCycles31_literal q c)).symm)

#print axioms nativeHochActualTensorPull31
#print axioms nativeHochActualTensorH_natural31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
