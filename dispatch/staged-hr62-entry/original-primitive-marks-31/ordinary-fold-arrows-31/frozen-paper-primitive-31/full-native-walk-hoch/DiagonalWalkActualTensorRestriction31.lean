import HigherReconstruction.DiagonalWalkActualTensorCochain31
import HigherReconstruction.DiagonalWalkNativeHochTensorPull31
import HigherReconstruction.DiagonalWalkActualCochainRestriction31

/-! Literal full restriction in the actual tensor coordinates, on
the whole actual native cochain map rather than any chosen model. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
variable {F : L.Embedding M} {x y : S} {r : ℤ}
set_option maxHeartbeats 1390000
set_option synthInstance.maxHeartbeats 151000

theorem nativeActualTensorPull_read31 (q : Total F) (f : multilinearTerms31 M r)
    (s : NativeHochShape31 S x y) (a : nativeHochTuple31 L s) :
    F.push x y (nativeHochDeg31 s+r)
      (nativeHochActualTensorLinear31 L r (actualWalkPull31 q r f) x y s (nativeHochPureTensor31 s a)) =
      (congrArg (·+r) (nativeHochShapeMap_deg31 F s)) ▸
        nativeHochActualTensorLinear31 M r f (F.obj x) (F.obj y) (nativeHochShapeMap31 F s)
          (nativeHochTensorMap31 F s (nativeHochPureTensor31 s a)) :=
  nativeHochTensorPull_pure31 q f.val f.property s a

#print axioms nativeActualTensorPull_read31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
