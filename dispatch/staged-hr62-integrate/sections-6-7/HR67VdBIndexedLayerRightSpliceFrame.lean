import HigherReconstruction.HR67VdBIndexedLayerSpliceScalars
import HigherReconstruction.HR67GZVertexBalancedOuter

/-! The already fixed right exterior action is linear on the same
layer when that layer is equipped with a separate balancing-label
module. The coordinate conjugate is read back to the original right
action, retaining its actual terminal vertex. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J} {n : ℕ}
  (A : VdBLeftIndexedLayer (k:=k) q n) (label : OriginalLengthWord q n → I) (s : I → k)

def vdBIndexedLayerRightSpliceFrame :
    letI : AddCommGroup A.carrier := A.add
    letI : Module (I → k) A.carrier := vdBIndexedLayerCoordModule A label
    Module.End (I → k) A.carrier := by
  letI : AddCommGroup A.carrier := A.add
  letI : Module (I → k) A.carrier := vdBIndexedLayerCoordModule A label
  letI : Module (I → k) (OriginalLengthWord q n → k) := endpointModule (k:=k) label
  let e := vdBIndexedLayerCoordEquiv A label
  exact e.symm.toLinearMap.comp ((endpointOuterScale label (originalWordFinish q n) s).comp e.toLinearMap)

theorem vdBIndexedLayerRightSpliceFrame_apply (x : A.carrier) :
    letI : AddCommGroup A.carrier := A.add
    letI : Module (I → k) A.carrier := vdBIndexedLayerCoordModule A label
    vdBIndexedLayerRightSpliceFrame A label s x = A.rightAct s x := by
  letI : AddCommGroup A.carrier := A.add
  letI : Module (I → k) A.carrier := vdBIndexedLayerCoordModule A label
  letI : Module (I → k) (OriginalLengthWord q n → k) := endpointModule (k:=k) label
  let e := vdBIndexedLayerCoordEquiv A label
  let F := endpointOuterScale label (originalWordFinish q n) s
  apply A.read_injective
  funext p
  change e (e.symm (F (e x))) p = A.read (A.rightAct s x) p
  calc
    _ = F (e x) p := congrFun (e.apply_symm_apply _) p
    _ = s (originalWordFinish q n p) * A.read x p :=
      endpointOuterScale_apply label (originalWordFinish q n) s (e x) p
    _ = _ := (A.read_rightAct s x p).symm

#print axioms vdBIndexedLayerRightSpliceFrame
#print axioms vdBIndexedLayerRightSpliceFrame_apply
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
