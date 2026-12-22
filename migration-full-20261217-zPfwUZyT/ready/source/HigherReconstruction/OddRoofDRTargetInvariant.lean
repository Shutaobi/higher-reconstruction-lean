import HigherReconstruction.OddRoofDRBlockSign
import HigherReconstruction.OddRoofDRTargetAction

/-! Each finite Taylor component lands in the fixed subspace for the
actual graded-linear permutation action on the output tensor. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant
open Finset
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym
open BlockSign TargetAction
open scoped DirectSum TensorProduct Classical
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W n m : ℕ}
  (T : Series P W) (degree rate : Fin n → ℤ) (hr : ∀ i, 1 ≤ rate i)

theorem target_term (c : Cut n m) (ρ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n))
    (x : ∀ i, Piece k I W degree rate i) :
    (outSigned P W m).act ρ (term T degree rate hr c π (PiTensorProduct.tprod k x)) =
      Weight.χ k (inversions (blockDegree c (degree ∘ π)) ρ) •
        term T degree rate hr (reorder c ρ) (π * slotPermutation c ρ)
          (PiTensorProduct.tprod k x) := by
  rw [term_tensor_reorder,LinearMap.comp_apply,LinearEquiv.coe_coe,term_at,
    PiTensorProduct.reindex_tprod,Equiv.symm_symm]
  let value : ∀ j, Degree P W (blockDegree c (degree ∘ π) j) := fun j =>
    Submodule.inclusion (tail_mono P (block_pos rate hr c π j))
      (Bang.rows (sizes c) (D degree c π) (R rate c π) T (fun t => hr (readIndex c π t))
        (fun t => x (readIndex c π t)) j)
  exact out_at P W ρ (blockDegree c (degree ∘ π)) value

theorem weighted_term (c : Cut n m) (ρ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n))
    (x : ∀ i, Piece k I W degree rate i) :
    (outSigned P W m).act ρ ((Weight.χ k (inversions degree π) * internal k c) •
      term T degree rate hr c π (PiTensorProduct.tprod k x)) =
      (Weight.χ k (inversions degree (π * slotPermutation c ρ)) * internal k (reorder c ρ)) •
        term T degree rate hr (reorder c ρ) (π * slotPermutation c ρ)
          (PiTensorProduct.tprod k x) := by
  rw [map_smul,target_term,smul_smul,term_weight_reorder]

theorem component_invariant (ρ : Equiv.Perm (Fin m)) :
    ((outSigned P W m).act ρ).comp (component T degree rate hr m) =
      component T degree rate hr m := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply,LinearMap.comp_apply,component,
    LinearMap.sum_apply,LinearMap.smul_apply,map_sum,weighted_term]
  let F (c : Cut n m) (π : Equiv.Perm (Fin n)) : OutTensor (k:=k) P W m :=
    (Weight.χ k (inversions degree π) * internal k c) •
      term T degree rate hr c π (PiTensorProduct.tprod k x)
  change (∑ c : Cut n m, ∑ π, F (reorder c ρ) (π * slotPermutation c ρ)) =
    ∑ c : Cut n m, ∑ π, F c π
  calc
    _ = ∑ c : Cut n m, ∑ π, F (reorder c ρ) π := by
      apply sum_congr rfl
      intro c _
      exact Equiv.sum_comp (Equiv.mulRight (slotPermutation c ρ)) (F (reorder c ρ))
    _ = _ := Equiv.sum_comp (cutPermutation ρ) (fun c => ∑ π, F c π)

theorem mixed_invariant (ρ : Equiv.Perm (Fin m)) :
    ((outSigned P W m).act ρ).comp (Mixed.assemble T rate hr m) =
      Mixed.assemble T rate hr m := by
  apply Mixed.mixed_ext
  intro d x
  rw [LinearMap.comp_apply,Mixed.assemble_at]
  exact LinearMap.congr_fun (component_invariant T d rate hr ρ) (PiTensorProduct.tprod k x)

#print axioms target_term
#print axioms weighted_term
#print axioms component_invariant
#print axioms mixed_invariant
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant
