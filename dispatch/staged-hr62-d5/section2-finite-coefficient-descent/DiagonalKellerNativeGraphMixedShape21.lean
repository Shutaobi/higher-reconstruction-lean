import HigherReconstruction.DiagonalWalkNativeHochTensorMap31
import HigherReconstruction.DiagonalKellerLiteralMixedGraphWalkFaces21

/-! A native triangular graph shape with one mixed P_F slot is the
original native shape append. Its tuple fills to the same literal
mixed Walk, and the graph suspension contributes exactly one less
than the degree using the unsuspended bimodule slot. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)
variable {a a₁ : S} {b₀ b : T}

def nativeGraphMixedShape21 (v : NativeHochShape31 S a a₁) (p : ℤ)
    (u : NativeHochShape31 T b₀ b) : NativeHochShape31 (S ⊕ T) (Sum.inr b₀) (Sum.inl a₁) :=
  nativeHochShapeAppend31 (nativeHochShapeMap31 (left F) v)
    (.cons (z:=Sum.inl a) p (nativeHochShapeMap31 (right F) u))

theorem nativeGraphMixedShape_degree21 (v : NativeHochShape31 S a a₁) (p : ℤ)
    (u : NativeHochShape31 T b₀ b) :
    nativeHochDeg31 (nativeGraphMixedShape21 F v p u) =
      nativeHochDeg31 v + (p-1+nativeHochDeg31 u) := by
  calc
    _ = nativeHochDeg31 (nativeHochShapeMap31 (left F) v) +
        (p-1+nativeHochDeg31 (nativeHochShapeMap31 (right F) u)) :=
      nativeHochShapeAppend_deg31 (nativeHochShapeMap31 (left F) v)
        (.cons (z:=Sum.inl a) p (nativeHochShapeMap31 (right F) u))
    _ = _ := by rw [nativeHochShapeMap_deg31,nativeHochShapeMap_deg31]

theorem nativeGraphMixedShape_output_degree21 (v : NativeHochShape31 S a a₁) (p : ℤ)
    (u : NativeHochShape31 T b₀ b) (r : ℤ) :
    nativeHochDeg31 (nativeGraphMixedShape21 F v p u)+r =
      (nativeHochDeg31 v+(p+nativeHochDeg31 u))+(r-1) := by
  rw [nativeGraphMixedShape_degree21]
  omega

def nativeGraphMixedTuple21 (v : NativeHochShape31 S a a₁) {p : ℤ}
    (u : NativeHochShape31 T b₀ b) (x : nativeHochTuple31 L v)
    (z : (M.hom b (F.obj a)).X p) (y : nativeHochTuple31 M u) :
    nativeHochTuple31 (glue F) (nativeGraphMixedShape21 F v p u) :=
  nativeHochTupleAppend31 (L:=glue F) (nativeHochShapeMap31 (left F) v)
    (.cons (z:=Sum.inl a) p (nativeHochShapeMap31 (right F) u))
    (nativeHochTupleMap31 (left F) v x) (z,nativeHochTupleMap31 (right F) u y)

theorem nativeGraphMixedTuple_fill21 (v : NativeHochShape31 S a a₁) {p : ℤ}
    (u : NativeHochShape31 T b₀ b) (x : nativeHochTuple31 L v)
    (z : (M.hom b (F.obj a)).X p) (y : nativeHochTuple31 M u) :
    nativeHochFill31 (glue F) (nativeGraphMixedShape21 F v p u) (nativeGraphMixedTuple21 F v u x z y) =
      literalMixedGraphWalk21 F (nativeHochFill31 L v x) z (nativeHochFill31 M u y) := by
  calc
    _ = (nativeHochFill31 (glue F) (nativeHochShapeMap31 (left F) v)
        (nativeHochTupleMap31 (left F) v x)).append
        (Walk.cons (L:=glue F) z (nativeHochFill31 (glue F) (nativeHochShapeMap31 (right F) u)
          (nativeHochTupleMap31 (right F) u y))) :=
      nativeHochFillAppend31 (L:=glue F) (nativeHochShapeMap31 (left F) v)
        (.cons (z:=Sum.inl a) p (nativeHochShapeMap31 (right F) u))
        (nativeHochTupleMap31 (left F) v x) (z,nativeHochTupleMap31 (right F) u y)
    _ = _ := congrArg₂ (fun v' u' => v'.append (Walk.cons (L:=glue F) z u'))
      (nativeHochFill_map31 (left F) v x).symm (nativeHochFill_map31 (right F) u y).symm

#print axioms nativeGraphMixedShape21
#print axioms nativeGraphMixedShape_degree21
#print axioms nativeGraphMixedShape_output_degree21
#print axioms nativeGraphMixedTuple_fill21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
