import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualWeightedCenterReflection31
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-! Finite Type-II reflected parameter carrier. A positive child
and its conjugate produce one original pair of real coordinates;
a fixed real child contributes only its horizontal coordinate.
This is an exact linear isomorphism, not a cardinality assumption
that can forget the mirror equation. The native child orbit
indexing must furnish the indicated equivariant enumeration. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31ARRTWCenterReflected31 {J : Type*} (σ : J ≃ J) : Submodule ℝ (J → ℝ × ℝ) :=
  LinearMap.ker (cf31ARRTWCenterReflection31 σ)

variable {J A B : Type*}

def cf31ARRTWCenterMirrorIndex31 (A B : Type*) : (A ⊕ A) ⊕ B ≃ (A ⊕ A) ⊕ B :=
  Equiv.sumCongr (Equiv.sumComm A A) (Equiv.refl B)

private def cf31ARRTWCenterClassRepresentative31 (e : (A ⊕ A) ⊕ B ≃ J)
    (z : (A → ℝ × ℝ) × (B → ℝ)) (j : J) : ℝ × ℝ :=
  match e.symm j with
  | .inl (.inl i) => z.1 i
  | .inl (.inr i) => bar (z.1 i)
  | .inr r => (z.2 r,0)

private theorem cf31ARRTWCenterMirrorRead31 (z : (A → ℝ × ℝ) × (B → ℝ))
    (t : (A ⊕ A) ⊕ B) :
    cf31ARRTWCenterClassRepresentative31 (Equiv.refl ((A ⊕ A) ⊕ B)) z
        (cf31ARRTWCenterMirrorIndex31 A B t) =
      bar (cf31ARRTWCenterClassRepresentative31 (Equiv.refl ((A ⊕ A) ⊕ B)) z t) := by
  rcases t with (a | a) | b
  · rfl
  · apply Prod.ext
    · rfl
    · change (z.1 a).2 = -(-(z.1 a).2)
      exact (neg_neg _).symm
  · apply Prod.ext
    · rfl
    · change (0 : ℝ) = -0
      exact neg_zero.symm

noncomputable def cf31ARRTWCenterReflectedEquiv31
    (σ : J ≃ J) (e : (A ⊕ A) ⊕ B ≃ J)
    (labels : ∀ j, σ (e j) = e (cf31ARRTWCenterMirrorIndex31 A B j)) :
    ((A → ℝ × ℝ) × (B → ℝ)) ≃ₗ[ℝ] cf31ARRTWCenterReflected31 σ where
  toFun z := ⟨cf31ARRTWCenterClassRepresentative31 e z,by
    change cf31ARRTWCenterReflection31 σ (cf31ARRTWCenterClassRepresentative31 e z) = 0
    funext j
    obtain ⟨l,rfl⟩ := e.surjective j
    change cf31ARRTWCenterClassRepresentative31 e z (σ (e l)) -
      bar (cf31ARRTWCenterClassRepresentative31 e z (e l)) = 0
    rw [labels]
    apply sub_eq_zero.mpr
    simpa only [cf31ARRTWCenterClassRepresentative31,Equiv.symm_apply_apply,Equiv.refl_symm,
      Equiv.refl_apply] using cf31ARRTWCenterMirrorRead31 z l⟩
  invFun z := (fun a => z.val (e (.inl (.inl a))),fun b => (z.val (e (.inr b))).1)
  left_inv z := by
    apply Prod.ext
    · funext a
      change cf31ARRTWCenterClassRepresentative31 e z (e (.inl (.inl a))) = z.1 a
      simp only [cf31ARRTWCenterClassRepresentative31,Equiv.symm_apply_apply]
    · funext b
      change (cf31ARRTWCenterClassRepresentative31 e z (e (.inr b))).1 = z.2 b
      simp only [cf31ARRTWCenterClassRepresentative31,Equiv.symm_apply_apply]
  right_inv z := by
    have hz (j : J) : z.val (σ j) = bar (z.val j) :=
      sub_eq_zero.mp (congrFun (show cf31ARRTWCenterReflection31 σ z.val = 0 from z.property) j)
    apply Subtype.ext
    funext j
    obtain ⟨l,rfl⟩ := e.surjective j
    rcases l with (a | a) | b
    · change cf31ARRTWCenterClassRepresentative31 e
        (fun a => z.val (e (.inl (.inl a))),fun b => (z.val (e (.inr b))).1) (e (.inl (.inl a))) = _
      simp only [cf31ARRTWCenterClassRepresentative31,Equiv.symm_apply_apply]
    · have r := hz (e (.inl (.inl a)))
      rw [labels] at r
      have eq : z.val (e (.inl (.inr a))) = bar (z.val (e (.inl (.inl a)))) := r
      change cf31ARRTWCenterClassRepresentative31 e
        (fun a => z.val (e (.inl (.inl a))),fun b => (z.val (e (.inr b))).1) (e (.inl (.inr a))) = _
      simp only [cf31ARRTWCenterClassRepresentative31,Equiv.symm_apply_apply]
      exact eq.symm
    · have r := hz (e (.inr b))
      rw [labels] at r
      have h : (z.val (e (.inr b))).2 = - (z.val (e (.inr b))).2 := congrArg Prod.snd r
      have z0 : (z.val (e (.inr b))).2 = 0 := by linarith only [h]
      change cf31ARRTWCenterClassRepresentative31 e
        (fun a => z.val (e (.inl (.inl a))),fun b => (z.val (e (.inr b))).1) (e (.inr b)) = _
      simp only [cf31ARRTWCenterClassRepresentative31,Equiv.symm_apply_apply]
      exact Prod.ext rfl z0.symm
  map_add' z y := by
    apply Subtype.ext
    funext j
    obtain ⟨l,rfl⟩ := e.surjective j
    change cf31ARRTWCenterClassRepresentative31 e (z+y) (e l) =
      cf31ARRTWCenterClassRepresentative31 e z (e l)+cf31ARRTWCenterClassRepresentative31 e y (e l)
    rcases l with (a | a) | b
    · simp only [cf31ARRTWCenterClassRepresentative31,Equiv.symm_apply_apply]
      rfl
    · simp only [cf31ARRTWCenterClassRepresentative31,Equiv.symm_apply_apply]
      exact map_add cf31ARRTWBarLinear31 (z.1 a) (y.1 a)
    · simp only [cf31ARRTWCenterClassRepresentative31,Equiv.symm_apply_apply]
      exact Prod.ext rfl (zero_add _).symm
  map_smul' r z := by
    apply Subtype.ext
    funext j
    obtain ⟨l,rfl⟩ := e.surjective j
    change cf31ARRTWCenterClassRepresentative31 e (r • z) (e l) =
      r • cf31ARRTWCenterClassRepresentative31 e z (e l)
    rcases l with (a | a) | b
    · simp only [cf31ARRTWCenterClassRepresentative31,Equiv.symm_apply_apply]
      rfl
    · simp only [cf31ARRTWCenterClassRepresentative31,Equiv.symm_apply_apply]
      exact map_smul cf31ARRTWBarLinear31 r (z.1 a)
    · simp only [cf31ARRTWCenterClassRepresentative31,Equiv.symm_apply_apply]
      exact Prod.ext rfl (mul_zero r).symm

theorem cf31ARRTWCenterReflected_finrank31 [Fintype A] [Fintype B]
    (σ : J ≃ J) (e : (A ⊕ A) ⊕ B ≃ J)
    (labels : ∀ j, σ (e j) = e (cf31ARRTWCenterMirrorIndex31 A B j)) :
    Module.finrank ℝ (cf31ARRTWCenterReflected31 σ) = 2 * Fintype.card A + Fintype.card B := by
  have h := (cf31ARRTWCenterReflectedEquiv31 σ e labels).finrank_eq.symm
  rw [Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_fintype_fun_eq_card] at h
  rw [show Module.finrank ℝ (ℝ × ℝ) = 2 by simp [Module.finrank_prod]] at h
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.mul_comm] using h

#print axioms cf31ARRTWCenterReflectedEquiv31
#print axioms cf31ARRTWCenterReflected_finrank31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
