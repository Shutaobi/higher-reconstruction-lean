import HigherReconstruction.DiagonalWalkNativeGraphPureShapes31
import HigherReconstruction.DiagonalWalkNativeHochTensorEquiv31
import HigherReconstruction.DiagonalWalkTransfer
import HigherReconstruction.DiagonalWalkRawDiff31

/-! Degreewise literal pure-rail extension on the original tensor graph.
The lift is not claimed to commute with d: the seam defect is precisely
what the triangular Hochschild cylinder must retain. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open PointRecovery.Morita.Hoch
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
variable (F : L.Embedding M) {a b : S} {c d : T} {r : ℤ}
set_option maxHeartbeats 1510000
set_option synthInstance.maxHeartbeats 157000
local notation "B" => (Table.Graph.glue F)

def nativeGraphLeftTensorAtImage31 (A : NativeHochTensorCochains31 L r)
    (u : NativeHochShape31 S a b) (s : NativeHochShape31 (S ⊕ T) (.inl a) (.inl b))
    (e : nativeHochShapeMap31 (Table.Graph.left F) u=s) :
    nativeHochTensor31 B s →ₗ[k] (L.hom a b).X (nativeHochDeg31 s+r) :=
  let G := Table.Graph.left F
  let i := nativeHochTensorMapEquiv31 (left_total F) u
  let j := nativeHochTensorReindex31 B e
  let eD := (congrArg (·+r) (nativeHochShapeMap_deg31 G u)).symm.trans
    (congrArg (fun t => nativeHochDeg31 t+r) e)
  (rawDiffTransportLM31 (L.hom a b) eD).comp ((A a b u).comp (i.symm.toLinearMap.comp j.symm.toLinearMap))

theorem nativeGraphLeftTensorAtImage_read31 (A : NativeHochTensorCochains31 L r)
    (u v : NativeHochShape31 S a b)
    (e : nativeHochShapeMap31 (Table.Graph.left F) u=nativeHochShapeMap31 (Table.Graph.left F) v)
    (x : nativeHochTensor31 L v) :
    nativeGraphLeftTensorAtImage31 F A u _ e (nativeHochTensorMap31 (Table.Graph.left F) v x)=
      ((congrArg (·+r) (nativeHochShapeMap_deg31 (Table.Graph.left F) v)).symm) ▸ A a b v x := by
  have hu := nativeGraphLeftShapeMap_injective31 F e
  subst u
  let E := nativeHochTensorMapEquiv31 (left_total F) v
  let eD := (congrArg (·+r) (nativeHochShapeMap_deg31 (Table.Graph.left F) v)).symm
  change rawDiffTransportLM31 (L.hom a b) eD (A a b v (E.symm (E x)))=eD ▸ A a b v x
  rw [E.symm_apply_apply,rawDiffTransportLM31_apply]

def nativeGraphLeftTensorAt31 (A : NativeHochTensorCochains31 L r)
    (s : NativeHochShape31 (S ⊕ T) (.inl a) (.inl b)) :
    nativeHochTensor31 B s →ₗ[k] (L.hom a b).X (nativeHochDeg31 s+r) := by
  classical
  exact if h : ∃ u, nativeHochShapeMap31 (Table.Graph.left F) u=s then
    nativeGraphLeftTensorAtImage31 F A (Classical.choose h) s (Classical.choose_spec h)
    else 0

def nativeGraphLeftTensorExt31 (A : NativeHochTensorCochains31 L r) : NativeHochTensorCochains31 B r
  | .inl _,.inl _,s => nativeGraphLeftTensorAt31 F A s
  | .inl _,.inr _,_ => 0
  | .inr _,.inl _,_ => 0
  | .inr _,.inr _,_ => 0

theorem nativeGraphLeftTensorExt_left31 (A : NativeHochTensorCochains31 L r)
    (v : NativeHochShape31 S a b) (x : nativeHochTensor31 L v) :
    nativeGraphLeftTensorExt31 F A (.inl a) (.inl b) (nativeHochShapeMap31 (Table.Graph.left F) v)
        (nativeHochTensorMap31 (Table.Graph.left F) v x)=
      ((congrArg (·+r) (nativeHochShapeMap_deg31 (Table.Graph.left F) v)).symm) ▸ A a b v x := by
  classical
  change nativeGraphLeftTensorAt31 F A (nativeHochShapeMap31 (Table.Graph.left F) v)
    (nativeHochTensorMap31 (Table.Graph.left F) v x)=_
  have h : ∃ u, nativeHochShapeMap31 (Table.Graph.left F) u =
      nativeHochShapeMap31 (Table.Graph.left F) v := ⟨v,rfl⟩
  unfold nativeGraphLeftTensorAt31
  rw [dif_pos h]
  exact nativeGraphLeftTensorAtImage_read31 F A _ _ _ x

theorem nativeGraphLeftTensorExt_right31 (A : NativeHochTensorCochains31 L r)
    (v : NativeHochShape31 T c d) (x : nativeHochTensor31 M v) :
    nativeGraphLeftTensorExt31 F A (.inr c) (.inr d) (nativeHochShapeMap31 (Table.Graph.right F) v)
        (nativeHochTensorMap31 (Table.Graph.right F) v x)=0 := rfl

#print axioms nativeGraphLeftTensorAtImage_read31
#print axioms nativeGraphLeftTensorExt_left31
#print axioms nativeGraphLeftTensorExt_right31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
