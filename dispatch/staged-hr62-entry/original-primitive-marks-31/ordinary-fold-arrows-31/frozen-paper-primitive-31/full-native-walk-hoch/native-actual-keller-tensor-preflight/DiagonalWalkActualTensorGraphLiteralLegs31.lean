import HigherReconstruction.DiagonalWalkActualTensorFullSlotPull31
import HigherReconstruction.DiagonalWalkPanels

/-! Literal restriction between ordinary full tensor cochains on
each actual Keller graph leg.  The input is now any tensor cochain,
not merely a cochain previously written in Walk coordinates.
These are exact map identities, with no invariance premise. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
variable {F : L.Embedding M} {x y : S} {r : ℤ}
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 153000

theorem nativeHochActualTensorPull_slotMap_all31 (q : Total F)
    (R : NativeHochTensorCochains31 M r) (s : NativeHochShape31 S x y) :
    (F.push x y (nativeHochDeg31 s+r)).comp
      ((nativeHochActualTensorPull31 q).app r R x y s) =
      (rawDiffTransportLM31 (M.hom (F.obj x) (F.obj y))
        (congrArg (·+r) (nativeHochShapeMap_deg31 F s))).comp
        ((R (F.obj x) (F.obj y) (nativeHochShapeMap31 F s)).comp
           (nativeHochTensorMap31 F s)) := by
  obtain ⟨f,rfl⟩ := (nativeHochActualTensorLinear31 M r).surjective R
  exact nativeHochActualTensorPull_slotMap31 q f s

theorem nativeHochActualTensorRightGraph_slotMap31 (F : L.Embedding M)
    (R : NativeHochTensorCochains31 (Graph.glue F) r) {x y : T} (s : NativeHochShape31 T x y) :
    (nativeHochActualTensorPull31 (Graph.right_total F)).app r R x y s =
      (rawDiffTransportLM31 ((Graph.glue F).hom (.inr x) (.inr y))
        (congrArg (·+r) (nativeHochShapeMap_deg31 (Graph.right F) s))).comp
        ((R (.inr x) (.inr y) (nativeHochShapeMap31 (Graph.right F) s)).comp
          (nativeHochTensorMap31 (Graph.right F) s)) := by
  exact nativeHochActualTensorPull_slotMap_all31 (Graph.right_total F) R s

theorem nativeHochActualTensorLeftGraph_slotMap31 (F : L.Embedding M)
    (R : NativeHochTensorCochains31 (Graph.glue F) r) (s : NativeHochShape31 S x y) :
    (nativeHochActualTensorPull31 (Graph.left_total F)).app r R x y s =
      (rawDiffTransportLM31 ((Graph.glue F).hom (.inl x) (.inl y))
        (congrArg (·+r) (nativeHochShapeMap_deg31 (Graph.left F) s))).comp
        ((R (.inl x) (.inl y) (nativeHochShapeMap31 (Graph.left F) s)).comp
          (nativeHochTensorMap31 (Graph.left F) s)) := by
  exact nativeHochActualTensorPull_slotMap_all31 (Graph.left_total F) R s

#print axioms nativeHochActualTensorPull_slotMap_all31
#print axioms nativeHochActualTensorRightGraph_slotMap31
#print axioms nativeHochActualTensorLeftGraph_slotMap31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
