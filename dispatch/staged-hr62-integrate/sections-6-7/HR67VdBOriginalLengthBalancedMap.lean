import HigherReconstruction.HR67VdBOriginalLengthCutAt
import HigherReconstruction.HR67GZVertexBalancedRead

/-! The linear map on the genuine tensor balanced at the terminal
label of the length-n input and the initial label of the length-m
input. The output slot carries the same cut label; it does not
replace the two exterior actions by the middle action. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (n m : ℕ)

def vdBOriginalLengthCutMiddle (p : OriginalLengthWord q (n+m)) : I :=
  matchingEndpointLabel (originalWordFinish q n) (originalWordStart q m)
    (vdBOriginalLengthCutAt q n m p)

theorem vdBOriginalLengthCutMiddle_reads (p : OriginalLengthWord q (n+m)) :
    vdBOriginalLengthCutMiddle q n m p =
      originalWordFinish q n (vdBOriginalLengthCutAt q n m p).val.1 ∧
    vdBOriginalLengthCutMiddle q n m p =
      originalWordStart q m (vdBOriginalLengthCutAt q n m p).val.2 :=
  ⟨rfl, (vdBOriginalLengthCutAt q n m p).property⟩

def vdBOriginalLengthCutPull :
    letI := endpointModule (k:=k)
      (matchingEndpointLabel (originalWordFinish q n) (originalWordStart q m))
    letI := endpointModule (k:=k) (vdBOriginalLengthCutMiddle q n m)
    (VdBOriginalLengthJunction q n m → k) →ₗ[I → k] (OriginalLengthWord q (n+m) → k) := by
  letI : Module (I → k) (VdBOriginalLengthJunction q n m → k) :=
    endpointModule (k:=k)
      (matchingEndpointLabel (originalWordFinish q n) (originalWordStart q m))
  letI : Module (I → k) (OriginalLengthWord q (n+m) → k) :=
    endpointModule (k:=k) (vdBOriginalLengthCutMiddle q n m)
  exact
    { toFun := fun f p => f (vdBOriginalLengthCutAt q n m p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def vdBOriginalLengthBalancedMap :
    letI := endpointModule (k:=k) (originalWordFinish q n)
    letI := endpointModule (k:=k) (originalWordStart q m)
    letI := endpointModule (k:=k) (vdBOriginalLengthCutMiddle q n m)
    ((OriginalLengthWord q n → k) ⊗[I → k] (OriginalLengthWord q m → k)) →ₗ[I → k]
      (OriginalLengthWord q (n+m) → k) := by
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordFinish q n)
  letI : Module (I → k) (OriginalLengthWord q m → k) :=
    endpointModule (k:=k) (originalWordStart q m)
  letI : Module (I → k) (VdBOriginalLengthJunction q n m → k) :=
    endpointModule (k:=k)
      (matchingEndpointLabel (originalWordFinish q n) (originalWordStart q m))
  letI : Module (I → k) (OriginalLengthWord q (n+m) → k) :=
    endpointModule (k:=k) (vdBOriginalLengthCutMiddle q n m)
  exact (vdBOriginalLengthCutPull (k:=k) q n m).comp
    (matchingEndpointTensorRead (k:=k) (originalWordFinish q n) (originalWordStart q m))

theorem vdBOriginalLengthBalancedMap_tmul
    (x : OriginalLengthWord q n → k) (y : OriginalLengthWord q m → k)
    (p : OriginalLengthWord q (n+m)) :
    letI := endpointModule (k:=k) (originalWordFinish q n)
    letI := endpointModule (k:=k) (originalWordStart q m)
    letI := endpointModule (k:=k) (vdBOriginalLengthCutMiddle q n m)
    vdBOriginalLengthBalancedMap (k:=k) q n m (x ⊗ₜ[I → k] y) p =
      x (vdBOriginalLengthCutAt q n m p).val.1 * y (vdBOriginalLengthCutAt q n m p).val.2 := by
  letI : Module (I → k) (OriginalLengthWord q n → k) :=
    endpointModule (k:=k) (originalWordFinish q n)
  letI : Module (I → k) (OriginalLengthWord q m → k) :=
    endpointModule (k:=k) (originalWordStart q m)
  letI : Module (I → k) (VdBOriginalLengthJunction q n m → k) :=
    endpointModule (k:=k)
      (matchingEndpointLabel (originalWordFinish q n) (originalWordStart q m))
  letI : Module (I → k) (OriginalLengthWord q (n+m) → k) :=
    endpointModule (k:=k) (vdBOriginalLengthCutMiddle q n m)
  change matchingEndpointTensorRead (k:=k) (originalWordFinish q n) (originalWordStart q m)
    (x ⊗ₜ[I → k] y) (vdBOriginalLengthCutAt q n m p) = _
  exact matchingEndpointTensorRead_tmul (originalWordFinish q n) (originalWordStart q m) x y
    (vdBOriginalLengthCutAt q n m p)

#print axioms vdBOriginalLengthCutMiddle_reads
#print axioms vdBOriginalLengthBalancedMap
#print axioms vdBOriginalLengthBalancedMap_tmul
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
