import HigherReconstruction.DiagonalSection31CFOriginalARRTWNativeChildCenterReflection31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualReflectedParameterOrbits31

/-! The real parent has its actual labelled parameter indices:
positive child, its reflected child, and zero height fixed child.
The original doubled permutation swaps the first two copies and
fixes the real copy. The equivariant enumeration is constructed
from original centre heights, and hence neither chosen ad hoc
nor taken as an external printed-coordinate hypothesis. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

abbrev CF31ARRTWNativePositiveChild31 (w₀ : CF31ARRTWEllipsoidProduct31 b n)
    (P : CF31ARRTWRetainedSubset31 b n) :=
  {C : CF31ARRTWNativeChildrenAt31 w₀ P.val // 0 < (cf31ARRTWNativeChildCenterAt31 w₀ P C).2}

abbrev CF31ARRTWNativeRealChild31 (w₀ : CF31ARRTWEllipsoidProduct31 b n)
    (P : CF31ARRTWRetainedSubset31 b n) :=
  {C : CF31ARRTWNativeChildrenAt31 w₀ P.val // (cf31ARRTWNativeChildCenterAt31 w₀ P C).2=0}

private theorem cf31ARRTWInvChildHeight_read31
    (w₀ : CF31ARRTWEllipsoidProduct31 b n) (hw₀ : w₀ ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (P : CF31ARRTWRetainedSubset31 b n)
    (inv : P.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = P.val)
    (C : CF31ARRTWNativeChildrenAt31 w₀ P.val) :
    (cf31ARRTWNativeChildCenterAt31 w₀ P (cf31ARRTWNativeChildReflection31 w₀ hw₀ P.val inv C)).2 =
      -(cf31ARRTWNativeChildCenterAt31 w₀ P C).2 :=
  congrArg Prod.snd (cf31ARRTWNativeChildCenter_readReflection31 w₀ hw₀ P inv C)

def cf31ARRTWNativeChildOrbitOrder31 (w₀ : CF31ARRTWEllipsoidProduct31 b n)
    (hw₀ : w₀ ∈ cf31ARRTWOpenEllipsoidClosure31 b n) (P : CF31ARRTWRetainedSubset31 b n)
    (inv : P.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = P.val) :
    ((CF31ARRTWNativePositiveChild31 w₀ P ⊕ CF31ARRTWNativePositiveChild31 w₀ P) ⊕
      CF31ARRTWNativeRealChild31 w₀ P) ≃ CF31ARRTWNativeChildrenAt31 w₀ P.val := by
  classical
  let σ := cf31ARRTWNativeChildReflection31 w₀ hw₀ P.val inv
  let h (C : CF31ARRTWNativeChildrenAt31 w₀ P.val) := (cf31ARRTWNativeChildCenterAt31 w₀ P C).2
  have hσ (C : CF31ARRTWNativeChildrenAt31 w₀ P.val) : h (σ C) = -h C :=
    cf31ARRTWInvChildHeight_read31 w₀ hw₀ P inv C
  let t (C : CF31ARRTWNativeChildrenAt31 w₀ P.val) :=
    if hp : 0 < h C then
      (Sum.inl (Sum.inl ⟨C,hp⟩) :
        (CF31ARRTWNativePositiveChild31 w₀ P ⊕ CF31ARRTWNativePositiveChild31 w₀ P) ⊕ CF31ARRTWNativeRealChild31 w₀ P)
    else if h0 : h C = 0 then Sum.inr ⟨C,h0⟩
    else Sum.inl (Sum.inr ⟨σ C,(hσ C).symm ▸ neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) h0)⟩)
  let e : ((CF31ARRTWNativePositiveChild31 w₀ P ⊕ CF31ARRTWNativePositiveChild31 w₀ P) ⊕
      CF31ARRTWNativeRealChild31 w₀ P) → CF31ARRTWNativeChildrenAt31 w₀ P.val
    | .inl (.inl C) => C.val
    | .inl (.inr C) => σ C.val
    | .inr C => C.val
  have invσ (C : CF31ARRTWNativeChildrenAt31 w₀ P.val) : σ (σ C) = C :=
    cf31ARRTWNativeChildReflection_involutive31 w₀ hw₀ P.val inv C
  refine ⟨e,t,?_ ,?_⟩
  · intro j
    rcases j with (C | C) | C
    · change t C.val = Sum.inl (Sum.inl C)
      exact dif_pos C.property
    · change t (σ C.val) = Sum.inl (Sum.inr C)
      have hneg : h (σ C.val) < 0 := (hσ C.val).symm ▸ neg_neg_of_pos C.property
      unfold t
      rw [dif_neg (not_lt_of_ge hneg.le),dif_neg hneg.ne]
      exact congrArg (fun z : CF31ARRTWNativePositiveChild31 w₀ P => Sum.inl (Sum.inr z))
        (Subtype.ext (invσ C.val))
    · change t C.val = Sum.inr C
      unfold t
      rw [dif_neg (show ¬ 0 < h C.val by rw [show h C.val = 0 from C.property]; exact lt_irrefl _),
        dif_pos C.property]
  · intro C
    change e (t C) = C
    unfold t
    by_cases hp : 0 < h C
    · rw [dif_pos hp]
      rfl
    · rw [dif_neg hp]
      by_cases h0 : h C = 0
      · rw [dif_pos h0]
        rfl
      · rw [dif_neg h0]
        exact invσ C

theorem cf31ARRTWNativeChildOrbitOrder_equivariant31 (w₀ : CF31ARRTWEllipsoidProduct31 b n)
    (hw₀ : w₀ ∈ cf31ARRTWOpenEllipsoidClosure31 b n) (P : CF31ARRTWRetainedSubset31 b n)
    (hP : P.val ∈ cf31ARRTWCanonicalNestedFamily31 w₀)
    (inv : P.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = P.val)
    (j : (CF31ARRTWNativePositiveChild31 w₀ P ⊕ CF31ARRTWNativePositiveChild31 w₀ P) ⊕
      CF31ARRTWNativeRealChild31 w₀ P) :
    let e := cf31ARRTWNativeChildOrbitOrder31 w₀ hw₀ P inv
    let σ := cf31ARRTWNativeChildReflection31 w₀ hw₀ P.val inv
    σ (e j) = e (cf31ARRTWCenterMirrorIndex31 _ _ j) := by
  intro e σ
  rcases j with (C | C) | C
  · rfl
  · exact cf31ARRTWNativeChildReflection_involutive31 w₀ hw₀ P.val inv C.val
  · exact (cf31ARRTWNativeChildCenter_realIffFixed31 w₀ hw₀ P hP inv C.val).mp C.property

#print axioms cf31ARRTWNativeChildOrbitOrder31
#print axioms cf31ARRTWNativeChildOrbitOrder_equivariant31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
