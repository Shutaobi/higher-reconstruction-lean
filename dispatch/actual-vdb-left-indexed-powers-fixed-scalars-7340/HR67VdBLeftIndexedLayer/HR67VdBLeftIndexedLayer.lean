import HigherReconstruction.HR67VdBOriginalLengthZero
import HigherReconstruction.HR67VdBOriginalPullScalar

/-! One tensor power with its actual additive group, exterior left
vertex action and exact native coordinates. A different module
instance for the right action is not used in the left tensor input. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped Classical

universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

structure VdBLeftIndexedLayer (n : ℕ) where
  carrier : Type u
  add : AddCommGroup carrier
  left :
    letI := add
    Module (I → k) carrier
  coords :
    letI := add
    letI := left
    letI := endpointModule (k:=k) (originalWordStart q n)
    carrier ≃ₗ[I → k] (OriginalLengthWord q n → k)

def vdBLeftIndexedZero : VdBLeftIndexedLayer (k:=k) q 0 where
  carrier := I → k
  add := inferInstance
  left := inferInstance
  coords := vdBOriginalLengthZeroEquiv (k:=k) q

variable {q} {n : ℕ}

def VdBLeftIndexedLayer.read (A : VdBLeftIndexedLayer (k:=k) q n) (x : A.carrier) :
    OriginalLengthWord q n → k := by
  letI : AddCommGroup A.carrier := A.add
  letI : Module (I → k) A.carrier := A.left
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordStart q n)
  exact A.coords x

theorem VdBLeftIndexedLayer.read_injective (A : VdBLeftIndexedLayer (k:=k) q n) :
    Function.Injective A.read := by
  letI : AddCommGroup A.carrier := A.add
  letI : Module (I → k) A.carrier := A.left
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordStart q n)
  exact A.coords.injective

theorem VdBLeftIndexedLayer.read_left (A : VdBLeftIndexedLayer (k:=k) q n)
    (s : I → k) (x : A.carrier) (p : OriginalLengthWord q n) :
    letI := A.add
    letI := A.left
    A.read (s • x) p = s (originalWordStart q n p) * A.read x p := by
  letI : AddCommGroup A.carrier := A.add
  letI : Module (I → k) A.carrier := A.left
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordStart q n)
  exact congrFun (map_smul A.coords s x) p

def VdBLeftIndexedLayer.ofAddEquiv (T : Type u) [AddCommGroup T]
    (e : T ≃+ (OriginalLengthWord q n → k)) : VdBLeftIndexedLayer (k:=k) q n := by
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordStart q n)
  exact
    { carrier := T
      add := inferInstance
      left := vdBOriginalPullScalar e
      coords := vdBOriginalPullScalarLinearEquiv e }

theorem VdBLeftIndexedLayer.ofAddEquiv_read (T : Type u) [AddCommGroup T]
    (e : T ≃+ (OriginalLengthWord q n → k)) (x : T) :
    (VdBLeftIndexedLayer.ofAddEquiv T e).read x = e x := rfl

#print axioms vdBLeftIndexedZero
#print axioms VdBLeftIndexedLayer.read_left
#print axioms VdBLeftIndexedLayer.ofAddEquiv
#print axioms VdBLeftIndexedLayer.ofAddEquiv_read
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
