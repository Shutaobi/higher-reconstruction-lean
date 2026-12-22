import HigherReconstruction.HR67VdBLeftIndexedLayerRight
import HigherReconstruction.HR67VdBOriginalCutRightUnit

/-! The two zero-length restrictions of transported native
multiplication on the entire indexed source layer. These are the
already marked left and right actions, not a definition of an
arbitrary source concatenation map. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J} {n : ℕ}
  (A : VdBLeftIndexedLayer (k:=k) q n)

def VdBLeftIndexedLayer.zeroSpliceLeft (s : I → k) (x : A.carrier) : A.carrier := by
  letI : AddCommGroup A.carrier := A.add
  exact (A.readAddEquiv).symm (fun p => originalNativeLengthProduct q
    ((vdBLeftIndexedZero (k:=k) q).read s) (A.read x) (vdBOriginalZeroPrefix q p))

def VdBLeftIndexedLayer.zeroSpliceRight (s : I → k) (x : A.carrier) : A.carrier := by
  letI : AddCommGroup A.carrier := A.add
  exact (A.readAddEquiv).symm (fun p => originalNativeLengthProduct q
    (A.read x) ((vdBLeftIndexedZero (k:=k) q).read s) (vdBOriginalZeroSuffix q p))

theorem VdBLeftIndexedLayer.zeroSpliceLeft_eq (s : I → k) (x : A.carrier) :
    A.zeroSpliceLeft s x = A.leftAct s x := by
  letI : AddCommGroup A.carrier := A.add
  let f : OriginalLengthWord q n → k := fun p => originalNativeLengthProduct q
    (vdBOriginalZeroScalar q s) (A.read x) (vdBOriginalZeroPrefix q p)
  apply A.read_injective
  funext p
  calc
    _ = f p := congrFun ((A.readAddEquiv).apply_symm_apply f) p
    _ = s (originalWordStart q n p) * A.read x p := vdBOriginalZeroPrefix_product q s (A.read x) p
    _ = _ := (A.read_leftAct s x p).symm

theorem VdBLeftIndexedLayer.zeroSpliceRight_eq (s : I → k) (x : A.carrier) :
    A.zeroSpliceRight s x = A.rightAct s x := by
  letI : AddCommGroup A.carrier := A.add
  let f : OriginalLengthWord q n → k := fun p => originalNativeLengthProduct q
    (A.read x) (vdBOriginalZeroScalar q s) (vdBOriginalZeroSuffix q p)
  apply A.read_injective
  funext p
  calc
    _ = f p := congrFun ((A.readAddEquiv).apply_symm_apply f) p
    _ = A.read x p * s (originalWordFinish q n p) := vdBOriginalZeroSuffix_product q s (A.read x) p
    _ = s (originalWordFinish q n p) * A.read x p := mul_comm _ _
    _ = _ := (A.read_rightAct s x p).symm

theorem VdBLeftIndexedLayer.zeroSplice_one (x : A.carrier) :
    A.zeroSpliceLeft (1 : I → k) x = x ∧ A.zeroSpliceRight (1 : I → k) x = x := by
  constructor
  · rw [A.zeroSpliceLeft_eq]
    letI : AddCommGroup A.carrier := A.add
    letI : Module (I → k) A.carrier := A.left
    exact one_smul (I → k) x
  · rw [A.zeroSpliceRight_eq]
    letI : AddCommGroup A.carrier := A.add
    letI : Module (I → k) A.carrier := A.right
    exact one_smul (I → k) x

#print axioms VdBLeftIndexedLayer.zeroSpliceLeft_eq
#print axioms VdBLeftIndexedLayer.zeroSpliceRight_eq
#print axioms VdBLeftIndexedLayer.zeroSplice_one
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
