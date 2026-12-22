import HigherReconstruction.GCClosed
import HigherReconstruction.GCCyclic

/-!
# The cyclic chain rule and equality of the complete Jacobian ideals
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace Chain
open Substitution
variable {K : Type u} [Fintype J] [Fintype K]

variable {I : Submodule k (Free k J)}

theorem partialD_in (hI : Closed I) (i : J) (x z : Free k J) (hz : z ∈ I) (n : ℕ) :
    partialD i n x z ∈ I := by
  induction n generalizing x z with
  | zero => exact I.zero_mem
  | succ n ih =>
    rw [partialD]
    exact I.add_mem (hI.left _ _ hz)
      (I.sum_mem fun a _ => ih _ _ (hI.right _ _ hz))

theorem D_in (hI : Closed I) (i : J) (x z : Free k J) (hz : z ∈ I) : D i x z ∈ I :=
  hI.complete _ fun n => ⟨_,partialD_in hI i x z hz n,depth_to_D i x z n⟩

theorem D_generator (i : J) (x : Free k J) : D i x 1 ∈ Jsub (asFormal x).val := by
  change (asFormal (D i x 1)).val ∈ jac _ _
  rw [D_cyclic]
  exact jac_contains (asFormal x).property i

theorem all_generators (hI : Closed I) (x : Free k J) (h : ∀ i, D i x 1 ∈ I) :
    Jsub (asFormal x).val ≤ I := by
  have hl : jac (order J) (asFormal x).val ≤ inSeries I := by
    apply jac_le hI.in_series
    intro a
    rw [←D_cyclic]
    exact inSeries_iff.mpr (h a)
  exact fun _ hy => inSeries_iff.mp (hl hy)

theorem D_image (F : Free k J ≃ₐ[k] Free k K) (i : K) (x : Free k J) :
    D i (F x) 1 ∈ (Jsub (asFormal x).val).comap F.symm.toLinearMap := by
  have he := D_change F i x 1
  rw [map_one] at he
  rw [he,rhs]
  apply Submodule.sum_mem
  intro a _
  apply D_in ((J_closed _).preimage F.symm)
  change F.symm (F _) ∈ Jsub _
  rw [AlgEquiv.symm_apply_apply]
  exact D_generator _ _

theorem image_le (F : Free k J ≃ₐ[k] Free k K) (x : Free k J) :
    Jsub (asFormal (F x)).val ≤ (Jsub (asFormal x).val).comap F.symm.toLinearMap :=
  all_generators ((J_closed _).preimage F.symm) _ fun i => D_image F i x

/-- The substitution can mix word lengths arbitrarily; closed Jacobian ideals are
transported exactly, not merely in a finite quotient. -/
theorem change_jacobian (F : Free k J ≃ₐ[k] Free k K) (x y : Free k J) :
    (asFormal (F y)).val ∈ jac (order K) (asFormal (F x)).val ↔
      (asFormal y).val ∈ jac (order J) (asFormal x).val := by
  constructor
  · intro h
    have hs : F.symm (F y) ∈ Jsub (asFormal x).val := image_le F x h
    rw [AlgEquiv.symm_apply_apply] at hs
    exact hs
  · intro h
    have hs := image_le F.symm (F x)
    rw [AlgEquiv.symm_apply_apply] at hs
    exact hs h

theorem jacobian_eq (F : Free k J ≃ₐ[k] Free k K) (x : Free k J) :
    Jsub (asFormal (F x)).val = (Jsub (asFormal x).val).map F.toLinearMap := by
  apply le_antisymm
  · intro y hy
    exact ⟨F.symm y,image_le F x hy,F.apply_symm_apply _⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (change_jacobian F x y).mpr hy

#print axioms D_image
#print axioms change_jacobian
#print axioms jacobian_eq
end Chain
end HigherReconstruction.PCDual.GZ.Jacobi
