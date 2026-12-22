import HigherReconstruction.HR67VdBIndexedLayerSpliceScalars
import HigherReconstruction.HR67GZVertexBalancedOuter

/-! The already fixed left exterior action is linear when the same
layer is equipped with its middle-label module. The pointwise
coordinate conjugate is read back to the original left action. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J} {n : ℕ}
  (A : VdBLeftIndexedLayer (k:=k) q n) (label : OriginalLengthWord q n → I) (s : I → k)

def vdBIndexedLayerLeftSpliceFrame :
    letI : AddCommGroup A.carrier := A.add
    letI : Module (I → k) A.carrier := vdBIndexedLayerCoordModule A label
    Module.End (I → k) A.carrier := by
  letI : AddCommGroup A.carrier := A.add
  letI : Module (I → k) A.carrier := vdBIndexedLayerCoordModule A label
  letI : Module (I → k) (OriginalLengthWord q n → k) := endpointModule (k:=k) label
  let e := vdBIndexedLayerCoordEquiv A label
  exact e.symm.toLinearMap.comp ((endpointOuterScale label (originalWordStart q n) s).comp e.toLinearMap)

theorem vdBIndexedLayerLeftSpliceFrame_apply (x : A.carrier) :
    letI : AddCommGroup A.carrier := A.add
    letI : Module (I → k) A.carrier := vdBIndexedLayerCoordModule A label
    vdBIndexedLayerLeftSpliceFrame A label s x = A.leftAct s x := by
  letI : AddCommGroup A.carrier := A.add
  letI : Module (I → k) A.carrier := vdBIndexedLayerCoordModule A label
  letI : Module (I → k) (OriginalLengthWord q n → k) := endpointModule (k:=k) label
  let e := vdBIndexedLayerCoordEquiv A label
  let F := endpointOuterScale label (originalWordStart q n) s
  apply A.read_injective
  funext p
  change e (e.symm (F (e x))) p = A.read (A.leftAct s x) p
  calc
    _ = F (e x) p := congrFun (e.apply_symm_apply _) p
    _ = s (originalWordStart q n p) * A.read x p :=
      endpointOuterScale_apply label (originalWordStart q n) s (e x) p
    _ = _ := (A.read_leftAct s x p).symm

#print axioms vdBIndexedLayerLeftSpliceFrame
#print axioms vdBIndexedLayerLeftSpliceFrame_apply
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
