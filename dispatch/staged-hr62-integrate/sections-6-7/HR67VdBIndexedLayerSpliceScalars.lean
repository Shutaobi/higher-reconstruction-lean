import HigherReconstruction.HR67VdBLeftIndexedLayerRight

/-! Retype the same coordinate equivalence for a specified vertex
label action. This leaves the source carrier and its additive group
unchanged. In particular the finish action is the previously fixed
right action; the splice output may instead use the actual cut label. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J} {n : ℕ}
  (A : VdBLeftIndexedLayer (k:=k) q n) (label : OriginalLengthWord q n → I)

def vdBIndexedLayerCoordModule :
    letI := A.add
    Module (I → k) A.carrier := by
  letI : AddCommGroup A.carrier := A.add
  letI : Module (I → k) (OriginalLengthWord q n → k) := endpointModule (k:=k) label
  exact vdBOriginalPullScalar (L:=I → k) A.readAddEquiv

def vdBIndexedLayerCoordEquiv :
    letI := A.add
    letI := vdBIndexedLayerCoordModule A label
    letI := endpointModule (k:=k) label
    A.carrier ≃ₗ[I → k] (OriginalLengthWord q n → k) := by
  letI : AddCommGroup A.carrier := A.add
  letI : Module (I → k) (OriginalLengthWord q n → k) := endpointModule (k:=k) label
  exact vdBOriginalPullScalarLinearEquiv (L:=I → k) A.readAddEquiv

theorem vdBIndexedLayerCoordEquiv_read (x : A.carrier) :
    letI := A.add
    letI := vdBIndexedLayerCoordModule A label
    letI := endpointModule (k:=k) label
    vdBIndexedLayerCoordEquiv A label x = A.read x := rfl

theorem vdBIndexedLayerCoord_finish :
    letI := A.add
    vdBIndexedLayerCoordModule A (originalWordFinish q n) = A.right := rfl

#print axioms vdBIndexedLayerCoordEquiv_read
#print axioms vdBIndexedLayerCoord_finish
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
