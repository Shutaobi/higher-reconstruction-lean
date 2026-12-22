import HigherReconstruction.HR67VdBChosenCornerProjectors
import HigherReconstruction.HR67VdBActualMiddleTensor

/-! Actual ordered length-two corner expansion, before any choice of
completed-path comparison. The first factor's right mark is matched
to the second factor's left mark inside the original tensor over ℓ. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open scoped Classical BigOperators TensorProduct

universe u
variable {k I X Y : Type u} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  (LX RX : (I → k) →ₐ[k] Module.End k X)
  (LY RY : (I → k) →ₐ[k] Module.End k Y)
  (commX : ∀ s t : I → k, Commute (LX s) (RX t))

include commX

theorem vdBActualCornerTensor_off (i m a n : I) (x : X) (y : Y) (hne : m ≠ a) :
    letI := vdBSplitActionModule RX
    letI := vdBSplitActionModule LY
    vdBCornerProjection LX RX i m x ⊗ₜ[I → k] vdBCornerProjection LY RY a n y = 0 := by
  letI : Module (I → k) X := vdBSplitActionModule RX
  letI : Module (I → k) Y := vdBSplitActionModule LY
  have hx : vdBCornerProjection LX RX i m x =
      RX (vdBSplitVertex k m) (LX (vdBSplitVertex k i) x) :=
    congrArg (fun f : Module.End k X => f x)
      (commX (vdBSplitVertex k i) (vdBSplitVertex k m)).eq
  change vdBCornerProjection LX RX i m x ⊗ₜ[I → k] vdBCornerProjection LY RY a n y = 0
  rw [hx]
  exact vdBActualMiddleTensor_different RX LY m a
    (LX (vdBSplitVertex k i) x) (RY (vdBSplitVertex k n) y) hne

/-- The exterior letters remain in the original order i→m→n.
No corner-to-completed-word map has been assumed. -/
theorem vdBActualCornerTensor_orderedSum [Fintype I] (x : X) (y : Y) :
    letI := vdBSplitActionModule RX
    letI := vdBSplitActionModule LY
    x ⊗ₜ[I → k] y = ∑ i : I, ∑ m : I, ∑ n : I,
      vdBCornerProjection LX RX i m x ⊗ₜ[I → k] vdBCornerProjection LY RY m n y := by
  letI : Module (I → k) X := vdBSplitActionModule RX
  letI : Module (I → k) Y := vdBSplitActionModule LY
  let Xc := fun i m => vdBCornerProjection LX RX i m x
  let Yc := fun a n => vdBCornerProjection LY RY a n y
  have hx : (∑ i : I, ∑ m : I, Xc i m) = x := by
    have h := congrArg (fun f : Module.End k X => f x) (vdBCornerProjection_sum LX RX)
    change (∑ i : I, ∑ m : I, vdBCornerProjection LX RX i m) x = x at h
    simpa only [LinearMap.sum_apply] using h
  have hy : (∑ a : I, ∑ n : I, Yc a n) = y := by
    have h := congrArg (fun f : Module.End k Y => f y) (vdBCornerProjection_sum LY RY)
    change (∑ a : I, ∑ n : I, vdBCornerProjection LY RY a n) y = y at h
    simpa only [LinearMap.sum_apply] using h
  change x ⊗ₜ[I → k] y = ∑ i : I, ∑ m : I, ∑ n : I, Xc i m ⊗ₜ[I → k] Yc m n
  calc
    _ = (∑ i : I, ∑ m : I, Xc i m) ⊗ₜ[I → k] (∑ a : I, ∑ n : I, Yc a n) :=
      congrArg₂ (TensorProduct.tmul (I → k)) hx.symm hy.symm
    _ = ∑ i : I, ∑ m : I, ∑ a : I, ∑ n : I, Xc i m ⊗ₜ[I → k] Yc a n := by
      rw [TensorProduct.sum_tmul]
      apply Finset.sum_congr rfl
      intro i _
      rw [TensorProduct.sum_tmul]
      apply Finset.sum_congr rfl
      intro m _
      rw [TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl (fun a _ => TensorProduct.tmul_sum _ _ _)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
      intro a _ ha
      apply Finset.sum_eq_zero
      intro n _
      exact vdBActualCornerTensor_off LX RX LY RY commX i m a n x y (Ne.symm ha)

#print axioms vdBActualCornerTensor_off
#print axioms vdBActualCornerTensor_orderedSum
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
