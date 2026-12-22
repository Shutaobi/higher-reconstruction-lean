import HigherReconstruction.PaperJoins.Sec081D5CovariantZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
open Moment Moment.Transfer
open scoped TensorProduct BigOperators
universe u
local notation "V5" => _root_.HigherReconstruction.D5Contact.Formal.Geometry.Moment.V

/-- This is the one-dimensional vertex representation of the same relative
presentation at the Cartan origin; it is not a second D5 family. -/
private def closedVertexOrigin22
    {K : Type u} [Field K] [Algebra (Cartan K) K]
    (origin : ∀ j : Fin 5, algebraMap (Cartan K) K (MvPolynomial.X j) = 0)
    (l : Option V5) :
    Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) K where
  E j := if j = l then 1 else 0
  X _ := 0
  U := 0
  Z := 0
  ortho i j := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      by_cases a : i = l
      · rw [if_pos a, one_mul]
      · rw [if_neg a, zero_mul]
    · rw [if_neg h]
      by_cases a : i = l
      · subst i
        rw [if_neg (Ne.symm h), mul_zero]
      · rw [if_neg a, zero_mul]
  source _ := mul_zero _
  target _ := zero_mul _
  sourceU := mul_zero _
  targetU := zero_mul _
  sourceZ := mul_zero _
  targetZ := zero_mul _
  extra := by simp [Algebra.smul_def, origin]
  first := by simp [Algebra.smul_def, origin]
  second := by simp [Algebra.smul_def, origin]
  fork := by simp [Algebra.smul_def, origin]
  pos := by simp [Algebra.smul_def, origin]
  neg := by simp [Algebra.smul_def, origin]
  one := by
    cases l with
    | none => simp
    | some j =>
      fin_cases j
      · change (0 : K) + (1 + 0 + 0 + 0 + 0) = 1
        simp
      · change (0 : K) + (0 + 1 + 0 + 0 + 0) = 1
        simp
      · change (0 : K) + (0 + 0 + 1 + 0 + 0) = 1
        simp
      · change (0 : K) + (0 + 0 + 0 + 1 + 0) = 1
        simp
      · change (0 : K) + (0 + 0 + 0 + 0 + 1) = 1
        simp

/-- Actual simultaneous six characters on K tensor_(Cartan K) Γ, read on
the original ten arrows and six projectors, with the explicit surjectivity
test for the product of all six. This is the degree-zero arrow quotient;
no assertion yet about the kernel after completing the surface centre. -/
theorem originalClosedVertexCharacters22
    {K Γ : Type u} [Field K] [Algebra (Cartan K) K] [Ring Γ] [Algebra (Cartan K) Γ]
    (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ)
    (initial : Extending.Universal T)
    (origin : ∀ j : Fin 5, algebraMap (Cartan K) K (MvPolynomial.X j) = 0) :
    ∃ χ : Option V5 → ((K ⊗[Cartan K] Γ) →ₐ[K] K),
      (∀ l j, χ l ((1 : K) ⊗ₜ[Cartan K] T.E j) = if j=l then 1 else 0) ∧
      (∀ l a, χ l ((1 : K) ⊗ₜ[Cartan K] T.X a) = 0) ∧
      (∀ l, χ l ((1 : K) ⊗ₜ[Cartan K] T.U) = 0 ∧
            χ l ((1 : K) ⊗ₜ[Cartan K] T.Z) = 0) ∧
      (∀ w : Option V5 → K, ∃ b : K ⊗[Cartan K] Γ, ∀ l, χ l b = w l) := by
  classical
  have oneChar (l : Option V5) :
      ∃ f : Γ →ₐ[Cartan K] K,
        (∀ j, f (T.E j) = if j=l then 1 else 0) ∧ (∀ a, f (T.X a) = 0) ∧
          f T.U = 0 ∧ f T.Z = 0 := by
    exact (initial (closedVertexOrigin22 origin l)).exists
  let src (l : Option V5) : Γ →ₐ[Cartan K] K := (oneChar l).choose
  let χ (l : Option V5) : (K ⊗[Cartan K] Γ) →ₐ[K] K :=
    Algebra.TensorProduct.lift (Algebra.ofId K K) (src l)
      (fun k t => Algebra.commutes k (src l t))
  have onSrc (l : Option V5) (a : Γ) :
      χ l ((1 : K) ⊗ₜ[Cartan K] a) = src l a := by
    change (1 : K) * src l a = src l a
    exact one_mul _
  have hE (l j) : χ l ((1 : K) ⊗ₜ[Cartan K] T.E j) = if j=l then 1 else 0 :=
    (onSrc l _).trans ((oneChar l).choose_spec.1 j)
  refine ⟨χ, hE, fun l a => (onSrc l _).trans ((oneChar l).choose_spec.2.1 a),
    fun l => ⟨(onSrc l _).trans (oneChar l).choose_spec.2.2.1,
      (onSrc l _).trans (oneChar l).choose_spec.2.2.2⟩, ?_⟩
  intro w
  have scale (l j : Option V5) :
      χ l (w j • ((1 : K) ⊗ₜ[Cartan K] T.E j)) =
        w j • χ l ((1 : K) ⊗ₜ[Cartan K] T.E j) :=
    (χ l).toLinearMap.map_smul (w j) ((1 : K) ⊗ₜ[Cartan K] T.E j)
  refine ⟨∑ j, w j • ((1 : K) ⊗ₜ[Cartan K] T.E j), ?_⟩
  intro l
  rw [map_sum, Finset.sum_eq_single l]
  · rw [scale l l, hE l l, if_pos rfl, smul_eq_mul, mul_one]
  · intro j _ hne
    rw [scale l j, hE l j, if_neg hne, smul_zero]
  · intro notMem
    exact (notMem (Finset.mem_univ l)).elim

#print axioms originalClosedVertexCharacters22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
