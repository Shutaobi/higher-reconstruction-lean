import HigherReconstruction.DiagonalBRTVCWBoundedSingularInternal
import HigherReconstruction.DiagonalBRTVCWBoundedMixedSquare

/-! Formula (9.1) commutes with the internal part on the actual Ω
stages. The target d changes sign on adding the suspended letter and
the source sign flips when arity increases. The same endpoint casts
and tensor maps appear in both routes. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularInternalTransition
open BoundedSingularStage (Carrier idx stageCast transition_index transitionStage)
open BoundedSingularInternal (postD preCast internalStage move move_comp omegaD_move post_idx pre_idx)
open BoundedSourceTensor (sourceD)
open BoundedOmegaDifferential (omegaD omegaD_prepend)
open BoundedInternal (internalSign internalSign_exact)
open BoundedExterior (exteriorSign)
open BoundedMixedSquare (exterior_sign_succ)
open GenericRaw (RowAt)
open scoped TensorProduct
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

private theorem omegaD_succ_lTensor (B : BoundedCoh R) (t : ℕ) (i : ℤ) :
    omegaD k B (t+1) i = -((omegaD k B t i).lTensor (Reduced k R)) := by
  refine TensorProduct.ext' (M:=Reduced k R) (N:=stage k (B.term i) t) ?_
  intro a x
  exact omegaD_prepend k B t i a x

private theorem postCorner (A B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (a : RowAt k (A.term i) (B.term (idx q p t i)) p t) :
    (postD k B q (p+1) (t+1) i).comp
        ((stageCast k B q p t i).comp (GenericRaw.prepend k p t a)) =
      -((stageCast k B (q+1) p t i).comp
        (GenericRaw.prepend k p t ((postD k B q p t i).comp a))) := by
  have hl : (move k B t (post_idx q (p+1) (t+1) i)).comp
      ((omegaD k B t (idx q (p+1) (t+1) i)).comp
        ((move k B t (transition_index q p t i)).comp a)) =
      (move k B t (transition_index (q+1) p t i)).comp
        ((move k B t (post_idx q p t i)).comp ((omegaD k B t (idx q p t i)).comp a)) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, omegaD_move, move_comp]
  have h := congrArg (fun u => u.lTensor (Reduced k R)) hl
  simp only [LinearMap.lTensor_comp, LinearMap.comp_assoc] at h
  change ((move k B t (post_idx q (p+1) (t+1) i)).lTensor (Reduced k R)).comp
      (omegaD k B (t+1) (idx q (p+1) (t+1) i)) ∘ₗ
        (((move k B t (transition_index q p t i)).lTensor (Reduced k R)).comp (a.lTensor (Reduced k R))) =
    -(((move k B t (transition_index (q+1) p t i)).lTensor (Reduced k R)).comp
      (((move k B t (post_idx q p t i)).comp ((omegaD k B t (idx q p t i)).comp a)).lTensor (Reduced k R)))
  rw [omegaD_succ_lTensor]
  simp only [LinearMap.comp_neg, LinearMap.neg_comp, LinearMap.lTensor_comp, LinearMap.comp_assoc]
  exact congrArg Neg.neg h

private theorem preCorner (A B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (a : RowAt k (A.term (i+1)) (B.term (idx q p t (i+1))) p t) :
    (preCast k B q (p+1) (t+1) i).comp
      (((stageCast k B q p t (i+1)).comp (GenericRaw.prepend k p t a)).comp (sourceD k A (p+1) i)) =
      (stageCast k B (q+1) p t i).comp
        (GenericRaw.prepend k p t ((preCast k B q p t i).comp (a.comp (sourceD k A p i)))) := by
  have hl : (move k B t (pre_idx q (p+1) (t+1) i)).comp
      ((move k B t (transition_index q p t (i+1))).comp (a.comp (sourceD k A p i))) =
      (move k B t (transition_index (q+1) p t i)).comp
        ((move k B t (pre_idx q p t i)).comp (a.comp (sourceD k A p i))) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, move_comp]
  have h := congrArg (fun u => u.lTensor (Reduced k R)) hl
  simp only [LinearMap.lTensor_comp, LinearMap.comp_assoc] at h
  change ((move k B t (pre_idx q (p+1) (t+1) i)).lTensor (Reduced k R)).comp
      ((((move k B t (transition_index q p t (i+1))).lTensor (Reduced k R)).comp
        (a.lTensor (Reduced k R))).comp ((sourceD k A p i).lTensor (Reduced k R))) =
    ((move k B t (transition_index (q+1) p t i)).lTensor (Reduced k R)).comp
      (((move k B t (pre_idx q p t i)).comp (a.comp (sourceD k A p i))).lTensor (Reduced k R))
  simp only [LinearMap.lTensor_comp, LinearMap.comp_assoc]
  exact h

private theorem sign_arity_succ (q : ℤ) (p : ℕ) :
    internalSign k q (p+1) = -internalSign k q p := by
  rw [internalSign_exact, internalSign_exact]
  by_cases h : (q+(p : ℤ)) % 2 = 0
  · have h' : (q+((p+1 : ℕ) : ℤ)) % 2 ≠ 0 := by omega
    rw [if_neg h', if_pos h]
  · have h' : (q+((p+1 : ℕ) : ℤ)) % 2 = 0 := by omega
    rw [if_pos h', if_neg h, neg_neg]

theorem transition_internal_square (q : ℤ) (t : ℕ) (a : Carrier k A B t q) :
    internalStage k (A:=A) (B:=B) q (t+1) (transitionStage k (A:=A) (B:=B) q t a) =
      transitionStage k (A:=A) (B:=B) (q+1) t (internalStage k (A:=A) (B:=B) q t a) := by
  funext p i
  cases p with
  | zero =>
    simp only [internalStage, transitionStage, LinearMap.comp_zero, LinearMap.zero_comp, smul_zero, sub_zero]
  | succ p =>
    simp only [internalStage, transitionStage, LinearMap.comp_sub, map_sub, map_smul,
      LinearMap.comp_smul, LinearMap.smul_comp, smul_sub, postCorner, preCorner]
    simp only [sign_arity_succ, exterior_sign_succ, smul_neg, neg_smul, smul_smul, neg_mul]
    rw [mul_comm (internalSign k q p) (exteriorSign k q)]

#print axioms transition_internal_square
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularInternalTransition
end
