import HigherReconstruction.KoszulExteriorCone
import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite-coordinate exactness by appending the last axis

The cone step is realized on the same exterior algebra and the
same coordinate functional, not on a merely equal-rank complex.
-/

namespace HigherReconstruction.KoszulFiniteExtension

open CompletedDiagonalOperators ExteriorCoordinates KoszulExteriorCone

noncomputable section

variable {R J K : Type*} [CommRing R] [Fintype J] [Fintype K]

def dot (w : J → R) : Module.Dual R (J → R) :=
  ∑ i, w i • LinearMap.proj i

theorem dot_apply (w x : J → R) : dot w x = ∑ i, w i * x i := by
  simp only [dot, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

def finSplitLast (R : Type*) [CommRing R] (n : ℕ) :
    (Fin (n + 1) → R) ≃ₗ[R] (Fin n → R) × R where
  toFun f := (fun j ↦ f j.castSucc, f (Fin.last n))
  invFun p := Fin.snoc (α := fun _ : Fin (n + 1) ↦ R) p.1 p.2
  left_inv f := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change Fin.snoc (α := fun _ : Fin (n + 1) ↦ R) _ _ (Fin.last n) = _
      rw [Fin.snoc_last]
    · change Fin.snoc (α := fun _ : Fin (n + 1) ↦ R) _ _ j.castSucc = _
      rw [Fin.snoc_castSucc]
  right_inv p := by
    apply Prod.ext
    · funext j
      exact Fin.snoc_castSucc (α := fun _ : Fin (n + 1) ↦ R) _ _ j
    · exact Fin.snoc_last (α := fun _ : Fin (n + 1) ↦ R) _ _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dot_split {n : ℕ} (w : Fin (n + 1) → R) :
    (dot w).comp (finSplitLast R n).symm.toLinearMap =
      splitWeight (dot fun i : Fin n ↦ w i.castSucc) (w (Fin.last n)) := by
  apply LinearMap.ext
  intro p
  rw [LinearMap.comp_apply]
  change dot w (Fin.snoc (α := fun _ : Fin (n + 1) ↦ R) p.1 p.2) = _
  rw [dot_apply, Fin.sum_univ_castSucc]
  simp only [splitWeight, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    dot_apply, LinearMap.smul_apply, ExteriorSplit.axisDual, LinearMap.snd_apply, smul_eq_mul,
    Fin.snoc_last, Fin.snoc_castSucc]

theorem exact_fin_step {n : ℕ} (w : Fin (n + 1) → R) (A : Ideal R)
    (h : ExactIn (dot fun i : Fin n ↦ w i.castSucc) A)
    (regular : ∀ x, w (Fin.last n) * x ∈ A → x ∈ A) :
    ExactIn (dot w) (A ⊔ Ideal.span {w (Fin.last n)}) := by
  have hp := exact_congr (finSplitLast R n).symm _ _ (exact_step _ _ _ h regular)
  have he : (splitWeight (dot fun i : Fin n ↦ w i.castSucc) (w (Fin.last n))).comp
      (finSplitLast R n).toLinearMap = dot w := by
    rw [← dot_split]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  change ExactIn ((splitWeight (dot fun i : Fin n ↦ w i.castSucc) (w (Fin.last n))).comp
    (finSplitLast R n).toLinearMap) _ at hp
  rwa [he] at hp

theorem dot_congr (e : J ≃ K) (w : K → R) :
    (dot fun i : J ↦ w (e i)).comp (piCongr R e).symm.toLinearMap = dot w := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, dot_apply, dot_apply]
  change ∑ i, w (e i) * x (e i) = ∑ i, w i * x i
  exact e.sum_comp fun i ↦ w i * x i

#print axioms dot_split
#print axioms exact_fin_step
#print axioms dot_congr

end

end HigherReconstruction.KoszulFiniteExtension

