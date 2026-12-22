import HigherReconstruction.DiagonalWalkNativeGraphMixedShape31
import HigherReconstruction.DiagonalWalkNativeGraphTermsExt31

/-! The shape of an original mixed input Walk is the exact original
one-seam shape. No coordinate or arbitrary reordering is used. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 151000

theorem nativeHochShapeOf_map31 {F : L.Embedding M} {x y : S} (z : Walk L x y) :
    nativeHochShapeOf31 (z.map F)=nativeHochShapeMap31 F (nativeHochShapeOf31 z) := by
  induction z with
  | nil => rfl
  | @cons y z p b t ih =>
      exact congrArg (NativeHochShape31.cons (z:=F.obj z) p) ih

variable (F : L.Embedding M)

theorem nativeGraphMixedWalk_shape31 {c d : T} {a b : S} {p : ℤ}
    (v : Walk L a b) (s : (M.hom d (F.obj a)).X p) (z : Walk M c d) :
    nativeHochShapeOf31 (nativeGraphMixedWalk31 F v s z)=
      nativeGraphMixedShape31 F (nativeHochShapeOf31 v) p (nativeHochShapeOf31 z) := by
  induction v with
  | nil =>
      exact congrArg (NativeHochShape31.cons (z:=.inl a) p)
        (nativeHochShapeOf_map31 (F:=Table.Graph.right F) z)
  | @cons e b q f t ih =>
      exact congrArg (NativeHochShape31.cons (z:=.inl b) q) ih

#print axioms nativeHochShapeOf_map31
#print axioms nativeGraphMixedWalk_shape31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
