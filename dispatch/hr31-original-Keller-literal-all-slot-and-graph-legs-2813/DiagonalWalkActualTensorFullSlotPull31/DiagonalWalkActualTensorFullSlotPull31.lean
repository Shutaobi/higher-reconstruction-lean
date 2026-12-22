import HigherReconstruction.DiagonalWalkActualTensorHRestriction31
import HigherReconstruction.DiagonalWalkRawDiff31

/-! The strict original map is literally the ordinary homogeneous
tensor restriction, now on each entire tensor product as a linear map.
The cochain values and the original embedding cannot be changed. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
variable {F : L.Embedding M} {x y : S} {r : ℤ}
set_option maxHeartbeats 1460000
set_option synthInstance.maxHeartbeats 155000

theorem nativeHochActualTensorPull_slotMap31 (q : Total F) (f : multilinearTerms31 M r)
    (s : NativeHochShape31 S x y) :
    (F.push x y (nativeHochDeg31 s+r)).comp
      ((nativeHochActualTensorPull31 q).app r (nativeHochActualTensorLinear31 M r f) x y s) =
      (rawDiffTransportLM31 (M.hom (F.obj x) (F.obj y))
        (congrArg (·+r) (nativeHochShapeMap_deg31 F s))).comp
        ((nativeHochActualTensorLinear31 M r f (F.obj x) (F.obj y) (nativeHochShapeMap31 F s)).comp
           (nativeHochTensorMap31 F s)) := by
  apply nativeHochTensor_ext31 s
  intro a
  simpa only [LinearMap.comp_apply,rawDiffTransportLM31_apply] using
    (nativeHochActualTensorPull_chain_read31 q f s a)

#print axioms nativeHochActualTensorPull_slotMap31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
