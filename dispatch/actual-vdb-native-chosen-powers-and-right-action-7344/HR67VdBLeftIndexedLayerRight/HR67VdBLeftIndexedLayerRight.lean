import HigherReconstruction.HR67VdBLeftIndexedLayer

/-! Right-label action on a fixed indexed power, read on the terminal
vertex of the same native path. The separate left action is not
overwritten when the power is used as the next tensor factor. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J} {n : ℕ}
  (A : VdBLeftIndexedLayer (k:=k) q n)

def VdBLeftIndexedLayer.readAddEquiv :
    letI := A.add
    A.carrier ≃+ (OriginalLengthWord q n → k) := by
  letI : AddCommGroup A.carrier := A.add
  letI : Module (I → k) A.carrier := A.left
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordStart q n)
  exact A.coords.toAddEquiv

def VdBLeftIndexedLayer.leftAct (s : I → k) (x : A.carrier) : A.carrier := by
  letI : AddCommGroup A.carrier := A.add
  letI : Module (I → k) A.carrier := A.left
  exact s • x

def VdBLeftIndexedLayer.right :
    letI := A.add
    Module (I → k) A.carrier := by
  letI : AddCommGroup A.carrier := A.add
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordFinish q n)
  exact vdBOriginalPullScalar A.readAddEquiv

def VdBLeftIndexedLayer.rightAct (s : I → k) (x : A.carrier) : A.carrier := by
  letI : AddCommGroup A.carrier := A.add
  letI : Module (I → k) A.carrier := A.right
  exact s • x

theorem VdBLeftIndexedLayer.read_leftAct (s : I → k) (x : A.carrier)
    (p : OriginalLengthWord q n) :
    A.read (A.leftAct s x) p = s (originalWordStart q n p) * A.read x p :=
  A.read_left s x p

theorem VdBLeftIndexedLayer.read_rightAct (s : I → k) (x : A.carrier)
    (p : OriginalLengthWord q n) :
    A.read (A.rightAct s x) p = s (originalWordFinish q n p) * A.read x p := by
  letI : AddCommGroup A.carrier := A.add
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordFinish q n)
  have h := vdBOriginalPullScalar_read A.readAddEquiv s x
  exact congrFun h p

theorem VdBLeftIndexedLayer.exteriorActs_comm (s t : I → k) (x : A.carrier) :
    A.leftAct s (A.rightAct t x) = A.rightAct t (A.leftAct s x) := by
  apply A.read_injective
  funext p
  rw [A.read_leftAct, A.read_rightAct, A.read_rightAct, A.read_leftAct]
  exact mul_left_comm _ _ _

#print axioms VdBLeftIndexedLayer.read_rightAct
#print axioms VdBLeftIndexedLayer.exteriorActs_comm
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
