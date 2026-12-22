import HigherReconstruction.DiagonalWalkNativeGraphPureShapes31
import HigherReconstruction.DiagonalWalkNativeHochTensorEquiv31
import HigherReconstruction.DiagonalWalkTransfer
import HigherReconstruction.DiagonalWalkRawDiff31

/-! Degreewise literal pure-right-rail extension on the original tensor graph.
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

def nativeGraphRightTensorAtImage31 (A : NativeHochTensorCochains31 M r)
    (u : NativeHochShape31 T c d) (s : NativeHochShape31 (S ⊕ T) (.inr c) (.inr d))
    (e : nativeHochShapeMap31 (Table.Graph.right F) u=s) :
    nativeHochTensor31 B s →ₗ[k] (M.hom c d).X (nativeHochDeg31 s+r) :=
  let G := Table.Graph.right F
  let i := nativeHochTensorMapEquiv31 (right_total F) u
  let j := nativeHochTensorReindex31 B e
  let eD := (congrArg (·+r) (nativeHochShapeMap_deg31 G u)).symm.trans
    (congrArg (fun t => nativeHochDeg31 t+r) e)
  (rawDiffTransportLM31 (M.hom c d) eD).comp ((A c d u).comp (i.symm.toLinearMap.comp j.symm.toLinearMap))

theorem nativeGraphRightTensorAtImage_read31 (A : NativeHochTensorCochains31 M r)
    (u v : NativeHochShape31 T c d)
    (e : nativeHochShapeMap31 (Table.Graph.right F) u=nativeHochShapeMap31 (Table.Graph.right F) v)
    (x : nativeHochTensor31 M v) :
    nativeGraphRightTensorAtImage31 F A u _ e (nativeHochTensorMap31 (Table.Graph.right F) v x)=
      ((congrArg (·+r) (nativeHochShapeMap_deg31 (Table.Graph.right F) v)).symm) ▸ A c d v x := by
  have hu := nativeGraphRightShapeMap_injective31 F e
  subst u
  let E := nativeHochTensorMapEquiv31 (right_total F) v
  let eD := (congrArg (·+r) (nativeHochShapeMap_deg31 (Table.Graph.right F) v)).symm
  change rawDiffTransportLM31 (M.hom c d) eD (A c d v (E.symm (E x)))=eD ▸ A c d v x
  rw [E.symm_apply_apply,rawDiffTransportLM31_apply]

def nativeGraphRightTensorAt31 (A : NativeHochTensorCochains31 M r)
    (s : NativeHochShape31 (S ⊕ T) (.inr c) (.inr d)) :
    nativeHochTensor31 B s →ₗ[k] (M.hom c d).X (nativeHochDeg31 s+r) := by
  classical
  exact if h : ∃ u, nativeHochShapeMap31 (Table.Graph.right F) u=s then
    nativeGraphRightTensorAtImage31 F A (Classical.choose h) s (Classical.choose_spec h)
    else 0

def nativeGraphRightTensorExt31 (A : NativeHochTensorCochains31 M r) : NativeHochTensorCochains31 B r
  | .inl _,.inl _,_ => 0
  | .inl _,.inr _,_ => 0
  | .inr _,.inl _,_ => 0
  | .inr _,.inr _,s => nativeGraphRightTensorAt31 F A s

theorem nativeGraphRightTensorExt_right31 (A : NativeHochTensorCochains31 M r)
    (v : NativeHochShape31 T c d) (x : nativeHochTensor31 M v) :
    nativeGraphRightTensorExt31 F A (.inr c) (.inr d) (nativeHochShapeMap31 (Table.Graph.right F) v)
        (nativeHochTensorMap31 (Table.Graph.right F) v x)=
      ((congrArg (·+r) (nativeHochShapeMap_deg31 (Table.Graph.right F) v)).symm) ▸ A c d v x := by
  classical
  change nativeGraphRightTensorAt31 F A (nativeHochShapeMap31 (Table.Graph.right F) v)
    (nativeHochTensorMap31 (Table.Graph.right F) v x)=_
  have h : ∃ u, nativeHochShapeMap31 (Table.Graph.right F) u =
      nativeHochShapeMap31 (Table.Graph.right F) v := ⟨v,rfl⟩
  unfold nativeGraphRightTensorAt31
  rw [dif_pos h]
  exact nativeGraphRightTensorAtImage_read31 F A _ _ _ x

theorem nativeGraphRightTensorExt_left31 (A : NativeHochTensorCochains31 M r)
    (v : NativeHochShape31 S a b) (x : nativeHochTensor31 L v) :
    nativeGraphRightTensorExt31 F A (.inl a) (.inl b) (nativeHochShapeMap31 (Table.Graph.left F) v)
        (nativeHochTensorMap31 (Table.Graph.left F) v x)=0 := rfl

#print axioms nativeGraphRightTensorAtImage_read31
#print axioms nativeGraphRightTensorExt_right31
#print axioms nativeGraphRightTensorExt_left31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
