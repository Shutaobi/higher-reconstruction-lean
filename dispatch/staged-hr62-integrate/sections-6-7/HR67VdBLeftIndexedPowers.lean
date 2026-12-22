import HigherReconstruction.HR67VdBLeftIndexedLayer
import HigherReconstruction.HR67VdBSameBalancedSuccessor

/-! Actual indexed balanced powers with zero power equal to ℓ and every
successor the same head tensored over ℓ with the previous power. The
new left action is read at the start label, not at the internal junction. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped Classical TensorProduct

universe u
variable {k I J X : Type u} [Field k] [Fintype I] [Fintype J]
  [AddCommGroup X] [Module (I → k) X]
  (q : GradedQuiver I J)
  (head :
    letI := endpointModule (k:=k) q.dst
    X ≃ₗ[I → k] (J → k))

def vdBLeftIndexedSucc (n : ℕ) (A : VdBLeftIndexedLayer (k:=k) q n) :
    VdBLeftIndexedLayer (k:=k) q (n+1) := by
  letI : AddCommGroup A.carrier := A.add
  letI : Module (I → k) A.carrier := A.left
  letI : Module (I → k) (J → k) := endpointModule (k:=k) q.dst
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordStart q n)
  letI : Module (I → k) (OriginalLengthWord q (n+1) → k) :=
    endpointModule (k:=k) (vdBOriginalLayerMiddleLabel q n)
  let e := vdBSameBalancedSuccessor q n head A.coords
  exact VdBLeftIndexedLayer.ofAddEquiv (X ⊗[I → k] A.carrier) e.toAddEquiv

theorem vdBLeftIndexedSucc_tmul (n : ℕ) (A : VdBLeftIndexedLayer (k:=k) q n)
    (x : X) (y : A.carrier) (p : OriginalWordJunction q n) :
    letI := A.add
    letI := A.left
    letI := endpointModule (k:=k) q.dst
    (vdBLeftIndexedSucc q head n A).read (x ⊗ₜ[I → k] y) (originalJunctionEquiv q n p) =
      head x p.val.1 * A.read y p.val.2 := by
  letI : AddCommGroup A.carrier := A.add
  letI : Module (I → k) A.carrier := A.left
  letI : Module (I → k) (J → k) := endpointModule (k:=k) q.dst
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordStart q n)
  letI : Module (I → k) (OriginalLengthWord q (n+1) → k) :=
    endpointModule (k:=k) (vdBOriginalLayerMiddleLabel q n)
  change vdBSameBalancedSuccessor q n head A.coords (x ⊗ₜ[I → k] y) (originalJunctionEquiv q n p) =
    head x p.val.1 * A.coords y p.val.2
  exact vdBSameBalancedSuccessor_tmul q n head A.coords x y p

def vdBLeftIndexedPowers : (n : ℕ) → VdBLeftIndexedLayer (k:=k) q n
  | 0 => vdBLeftIndexedZero (k:=k) q
  | n+1 => vdBLeftIndexedSucc q head n (vdBLeftIndexedPowers n)

theorem vdBLeftIndexedPowers_zero :
    vdBLeftIndexedPowers q head 0 = vdBLeftIndexedZero (k:=k) q := rfl

theorem vdBLeftIndexedPowers_succ (n : ℕ) :
    vdBLeftIndexedPowers q head (n+1) =
      vdBLeftIndexedSucc q head n (vdBLeftIndexedPowers q head n) := rfl

#print axioms vdBLeftIndexedSucc
#print axioms vdBLeftIndexedSucc_tmul
#print axioms vdBLeftIndexedPowers
#print axioms vdBLeftIndexedPowers_succ
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
