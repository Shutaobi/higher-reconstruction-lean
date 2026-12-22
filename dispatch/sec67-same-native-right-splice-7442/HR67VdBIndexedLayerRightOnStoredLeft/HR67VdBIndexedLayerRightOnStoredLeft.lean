import HigherReconstruction.HR67VdBLeftIndexedLayerRight
import HigherReconstruction.HR67GZVertexBalancedOuter

/-! The existing right endpoint action is an endomorphism for the
literal stored left module. The conjugating equivalence is D.coords
itself, not the equivalence for a newly pulled start-label module. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J} {n : ℕ}
  (D : VdBLeftIndexedLayer (k:=k) q n) (s : I → k)

def vdBIndexedLayerRightOnStoredLeft :
    letI : AddCommGroup D.carrier := D.add
    letI : Module (I → k) D.carrier := D.left
    Module.End (I → k) D.carrier := by
  letI : AddCommGroup D.carrier := D.add
  letI : Module (I → k) D.carrier := D.left
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordStart q n)
  let e : D.carrier ≃ₗ[I → k] (OriginalLengthWord q n → k) := D.coords
  let F := endpointOuterScale (originalWordStart q n) (originalWordFinish q n) s
  exact e.symm.toLinearMap.comp (F.comp e.toLinearMap)

theorem vdBIndexedLayerRightOnStoredLeft_apply (x : D.carrier) :
    letI : AddCommGroup D.carrier := D.add
    letI : Module (I → k) D.carrier := D.left
    vdBIndexedLayerRightOnStoredLeft D s x = D.rightAct s x := by
  letI : AddCommGroup D.carrier := D.add
  letI : Module (I → k) D.carrier := D.left
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordStart q n)
  let e : D.carrier ≃ₗ[I → k] (OriginalLengthWord q n → k) := D.coords
  let F := endpointOuterScale (originalWordStart q n) (originalWordFinish q n) s
  apply D.read_injective
  funext p
  change e (e.symm (F (e x))) p = D.read (D.rightAct s x) p
  calc
    _ = F (e x) p := congrFun (e.apply_symm_apply _) p
    _ = s (originalWordFinish q n p) * D.read x p :=
      endpointOuterScale_apply (originalWordStart q n) (originalWordFinish q n) s (e x) p
    _ = _ := (D.read_rightAct s x p).symm

#print axioms vdBIndexedLayerRightOnStoredLeft
#print axioms vdBIndexedLayerRightOnStoredLeft_apply
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
