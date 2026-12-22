import HigherReconstruction.DiagonalBRTVSYStalkGenericFacePair

/-
The finite-index bijection proof in paired_sum_zero is adapted from
Mathlib.AlgebraicTopology.AlternatingFaceMapComplex.d_squared.

Copyright (c) 2021 Joël Riou. All rights reserved.
Authors of the Mathlib source: Joël Riou, Adam Topaz, Johan Commelin.
Released under the Apache License, Version 2.0.
-/

/-!
# Cancellation on the actual normalized stalk coface

The double raw face sum is paired by transpose and successor.
Only the signed sum is descended, using the existing literal
normalized tensor map and its packed-word extensionality.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericFaceCore

open scoped BigOperators

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (M : Coh R) {N : Coh R}

def alternating (n t : ℕ) (F : WordFun k M N n t) : WordFun k M N (n + 1) t :=
  fun w x => -(∑ i : Fin (n + 2), GenericRaw.eps k i.val • face k M n t F i w x)

/-- Only the front case applies a nontrivial linear map to the values
in this finite sum; in the other cases the inputs are re-indexed. -/
theorem face_neg_sum {s : ℕ} (n t : ℕ) (c : Fin s → k)
    (F : Fin s → WordFun k M N n t) (j : Fin (n + 2))
    (w : Fin (n + 1) → R) (x : stage k M 0) :
    face k M n t (fun v y => -(∑ i, c i • F i v y)) j w x =
      -(∑ i, c i • face k M n t (F i) j w x) := by
  cases j using Fin.cases with
  | zero => simp only [face_zero, front, map_neg, map_sum, map_smul]
  | succ j =>
      cases j using Fin.lastCases with
      | last => simp only [face_back, back]
      | cast j => simp only [face_adjacent, adjacent]

/-- Cancellation pairs each lower-triangular (inner, outer) index
with (outer, inner + 1). The face value agrees and the sign changes. -/
theorem paired_sum_zero (n t : ℕ) (F : WordFun k M N n t)
    (w : Fin (n + 2) → R) (x : stage k M 0) :
    (∑ j : Fin (n + 3), ∑ i : Fin (n + 2),
      GenericRaw.eps k j.val •
        (GenericRaw.eps k i.val • face k M (n + 1) t (face k M n t F i) j w x)) = 0 := by
  classical
  let P := Fin (n + 2) × Fin (n + 3)
  let z : P → stage k N t := fun ij =>
    GenericRaw.eps k ij.2.val •
      (GenericRaw.eps k ij.1.val • face k M (n + 1) t (face k M n t F ij.1) ij.2 w x)
  have hSum :
      (∑ j : Fin (n + 3), ∑ i : Fin (n + 2),
        GenericRaw.eps k j.val •
          (GenericRaw.eps k i.val • face k M (n + 1) t (face k M n t F i) j w x)) =
        ∑ ij : P, z ij := by
    rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ]
  rw [hSum]
  let S : Finset P := {ij : P | ij.2.val ≤ ij.1.val}
  rw [← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right ij.1.isLt), ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.coe_castLT] at hij ⊢
    omega
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using congrArg Prod.snd h,
      by simpa [φ, Fin.castSucc_castLT] using congrArg Fin.castSucc (congrArg Prod.fst h)⟩
  · rintro ⟨i', j'⟩ hij'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred <| ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero'] at hij'
    · simpa [S] using Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i, j⟩ hij
    have hj : j.val ≤ i.val := (Finset.mem_filter.mp hij).2
    change GenericRaw.eps k j.val •
        (GenericRaw.eps k i.val • face k M (n + 1) t (face k M n t F i) j w x) =
      -(GenericRaw.eps k i.succ.val •
        (GenericRaw.eps k (j.castLT (lt_of_le_of_lt hj i.isLt)).val •
          face k M (n + 1) t (face k M n t F (j.castLT (lt_of_le_of_lt hj i.isLt))) i.succ w x))
    rw [pair_law k M n t F i j hj w x]
    simp only [Fin.val_succ, Fin.coe_castLT, GenericRaw.eps_succ, neg_mul, neg_smul, neg_neg, smul_smul,
      mul_comm]

theorem alternating_square (n t : ℕ) (F : WordFun k M N n t)
    (w : Fin (n + 2) → R) (x : stage k M 0) :
    alternating k M (n + 1) t (alternating k M n t F) w x = 0 := by
  unfold alternating
  simp only [face_neg_sum, smul_neg, Finset.sum_neg_distrib, neg_neg, Finset.smul_sum]
  exact paired_sum_zero k M n t F w x

/-- This is the square of the existing actual normalized map at
every target stage and every source arity, not merely on a raw bar. -/
theorem coface_square (n t : ℕ) :
    (GenericTensorDescend.coface k R M (N:=N) (n + 1) t).comp
      (GenericTensorDescend.coface k R M n t) = 0 := by
  apply LinearMap.ext
  intro g
  change GenericTensorDescend.coface k R M (n + 1) t
      (GenericTensorDescend.coface k R M n t g) = 0
  apply GenericTensorDescend.ext_packed k R M (stage k N t) (n + 2)
  intro w x
  have hInner :
      readPacked k M (n + 1) t (GenericTensorDescend.coface k R M n t g) =
        alternating k M n t (readPacked k M n t g) :=
    funext fun v => funext fun y => coface_face_sum k M n t g v y
  change readPacked k M (n + 2) t (GenericTensorDescend.coface k R M (n + 1) t
      (GenericTensorDescend.coface k R M n t g)) w x = 0
  rw [coface_face_sum]
  change alternating k M (n + 1) t
      (readPacked k M (n + 1) t (GenericTensorDescend.coface k R M n t g)) w x = 0
  rw [hInner]
  exact alternating_square k M n t (readPacked k M n t g) w x

#print axioms face_neg_sum
#print axioms paired_sum_zero
#print axioms alternating_square
#print axioms coface_square

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericFaceCore
end
