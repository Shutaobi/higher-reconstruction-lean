import HigherReconstruction.HR67VdBSplitVertexIdempotents
import HigherReconstruction.HR67VdBActualTensorAction
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! A true right/left middle tensor of two original VdB generator
spaces. For the commutative split vertex algebra the right action is
written as its algebra map into linear endomorphisms. No preselected
coordinates or whole corner decomposition are needed. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open scoped Classical TensorProduct

universe u
variable {k I X : Type u} [Field k] [AddCommGroup X] [Module k X]

theorem vdBMiddleMarkActs_onMark (A : (I → k) →ₐ[k] Module.End k X) (j i : I) (x : X) :
    A (vdBSplitVertex k j) (A (vdBSplitVertex k i) x) =
      if j = i then A (vdBSplitVertex k j) x else 0 := by
  change (A (vdBSplitVertex k j) * A (vdBSplitVertex k i)) x = _
  rw [← map_mul, vdBSplitVertex_mul]
  by_cases h : j = i <;> simp [h]

theorem vdBMiddleCut_afterAction (A : (I → k) →ₐ[k] Module.End k X)
    (j : I) (s : I → k) (x : X) :
    A (vdBSplitVertex k j) (A s x) = (s j) • A (vdBSplitVertex k j) x := by
  calc
    _ = A (vdBSplitVertex k j * s) x :=
      (congrArg (fun f : Module.End k X => f x) (map_mul A (vdBSplitVertex k j) s)).symm
    _ = A (s j • vdBSplitVertex k j) x :=
      congrArg (fun t : I → k => A t x)
        ((mul_comm (vdBSplitVertex k j) s).trans (vdBSplitVertex_scalar k s j))
    _ = _ := congrArg (fun f : Module.End k X => f x) (map_smul A (s j) (vdBSplitVertex k j))

variable {Y : Type u} [AddCommGroup Y] [Module k Y]
  (R : (I → k) →ₐ[k] Module.End k X) (L : (I → k) →ₐ[k] Module.End k Y)

/-- The actual tensor is over ℓ. Sliding the left tensorand's middle
idempotent to the other factor annihilates a different middle mark. -/
theorem vdBActualMiddleTensor_different (j i : I) (x : X) (y : Y) (h : j ≠ i) :
    letI := vdBSplitActionModule R
    letI := vdBSplitActionModule L
    (R (vdBSplitVertex k j) x ⊗ₜ[I → k] L (vdBSplitVertex k i) y) = 0 := by
  letI : Module (I → k) X := vdBSplitActionModule R
  letI : Module (I → k) Y := vdBSplitActionModule L
  let e := vdBSplitVertex k j
  let u := R e x
  let v := L (vdBSplitVertex k i) y
  have hu : e • u = u := (vdBMiddleMarkActs_onMark R j j x).trans (if_pos rfl)
  have hv : e • v = 0 := (vdBMiddleMarkActs_onMark L j i y).trans (if_neg h)
  change u ⊗ₜ[I → k] v = 0
  calc
    _ = (e • u) ⊗ₜ[I → k] v := by rw [hu]
    _ = u ⊗ₜ[I → k] (e • v) := TensorProduct.smul_tmul (R:=I → k) e u v
    _ = _ := by rw [hv, TensorProduct.tmul_zero]

theorem vdBActualMiddleTensor_matched (j : I) (x : X) (y : Y) :
    letI := vdBSplitActionModule R
    letI := vdBSplitActionModule L
    let e := vdBSplitVertex k j
    let u := R e x
    let v := L e y
    ((e • u) ⊗ₜ[I → k] v) = u ⊗ₜ[I → k] v ∧
      (u ⊗ₜ[I → k] (e • v)) = u ⊗ₜ[I → k] v := by
  letI : Module (I → k) X := vdBSplitActionModule R
  letI : Module (I → k) Y := vdBSplitActionModule L
  let e := vdBSplitVertex k j
  let u := R e x
  let v := L e y
  have hu : e • u = u := (vdBMiddleMarkActs_onMark R j j x).trans (if_pos rfl)
  have hv : e • v = v := (vdBMiddleMarkActs_onMark L j j y).trans (if_pos rfl)
  change (e • u) ⊗ₜ[I → k] v = u ⊗ₜ[I → k] v ∧
    u ⊗ₜ[I → k] (e • v) = u ⊗ₜ[I → k] v
  rw [hu, hv]
  exact ⟨rfl, rfl⟩

#print axioms vdBMiddleMarkActs_onMark
#print axioms vdBMiddleCut_afterAction
#print axioms vdBActualMiddleTensor_different
#print axioms vdBActualMiddleTensor_matched
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
