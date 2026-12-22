import HigherReconstruction.DiagonalWalkActualTensorHRestrictCore31
import HigherReconstruction.DiagonalWalkActualTensorRestriction31
import HigherReconstruction.DiagonalWalkActualHRestriction31

/-! The actual tensor presentation is natural on the *same* strict
full restriction, both before taking cycles and on its original
cohomology classes. No independently chosen HH isomorphism is used. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalClasses DiagonalTower
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} {F : L.Embedding M}
variable (q : Total F) {r : ℤ} {x y : S}
set_option maxHeartbeats 1520000
set_option synthInstance.maxHeartbeats 156000

theorem nativeHochActualTensorPull_chain_read31 (f : multilinearTerms31 M r)
    (s : NativeHochShape31 S x y) (a : nativeHochTuple31 L s) :
    F.push x y (nativeHochDeg31 s+r)
      ((nativeHochActualTensorPull31 q).app r (nativeHochActualTensorLinear31 M r f)
        x y s (nativeHochPureTensor31 s a)) =
      (congrArg (·+r) (nativeHochShapeMap_deg31 F s)) ▸
        nativeHochActualTensorLinear31 M r f (F.obj x) (F.obj y) (nativeHochShapeMap31 F s)
          (nativeHochTensorMap31 F s (nativeHochPureTensor31 s a)) := by
  change F.push x y (nativeHochDeg31 s+r)
      (nativeHochActualTensorLinear31 L r (actualWalkPull31 q r ((nativeHochActualTensorLinear31 M r).symm
        (nativeHochActualTensorLinear31 M r f))) x y s (nativeHochPureTensor31 s a)) = _
  rw [LinearEquiv.symm_apply_apply]
  exact nativeActualTensorPull_read31 q f s a

#print axioms nativeHochActualTensorPull_chain_read31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
