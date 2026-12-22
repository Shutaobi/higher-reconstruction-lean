import HigherReconstruction.MoserVariation

/-!
# Algebraic tangent image as a cyclic ideal span

This is the polynomial word model for the tangent formula in §7.2.
Products and cyclic rotations are actual maps. The factors identified
as augmented really have vanishing constant term. Extension to
truncated derivations and the analytic orbit statement is separate.
-/

noncomputable section
namespace HigherReconstruction.Moser

open Finset

variable {k X : Type*} [Field k] [Fintype X] [DecidableEq X]

abbrev augmented (k X : Type*) [Field k] :=
  LinearMap.ker (Finsupp.lapply (R := k) (M := k) (α := List X) ([] : List X))

omit [Fintype X] [DecidableEq X] in
theorem cat_const (p q : Poly k X) :
    cat k X p q [] = p [] * q [] := by
  induction p using word_ind with
  | one u =>
    induction q using word_ind with
    | one v =>
      rw [cat_word]
      cases u <;> cases v <;> simp [word]
    | zero => simp
    | add p q hp hq =>
      rw [map_add (cat k X (word k u)), Finsupp.add_apply, hp, hq, Finsupp.add_apply, mul_add]
    | smul a p hp =>
      rw [map_smul (cat k X (word k u)), Finsupp.smul_apply, hp, Finsupp.smul_apply]
      simp only [smul_eq_mul]
      exact mul_left_comm _ _ _
  | zero => simp
  | add p r hp hr =>
      rw [map_add (cat k X), LinearMap.add_apply, Finsupp.add_apply, hp, hr,
        Finsupp.add_apply, add_mul]
  | smul a p hp =>
      rw [map_smul (cat k X), LinearMap.smul_apply, Finsupp.smul_apply, hp,
        Finsupp.smul_apply]
      simp only [smul_eq_mul, mul_assoc]

omit [Fintype X] [DecidableEq X] in
theorem cat_empty_right (p : Poly k X) : cat k X p (word k []) = p := by
  induction p using word_ind with
  | one v => simp
  | zero => simp
  | add p q hp hq => rw [map_add (cat k X), LinearMap.add_apply, hp, hq]
  | smul a p hp => rw [map_smul (cat k X), LinearMap.smul_apply, hp]

def tangent (p : Poly k X) : (X → augmented k X) →ₗ[k] Cyc k X where
  toFun D := ∑ i, trace k X (cat k X (D i).val (deriv k i p))
  map_add' D E := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change trace k X (cat k X ((D i).val+(E i).val) (deriv k i p)) = _
    rw [map_add (cat k X), LinearMap.add_apply, map_add (trace k X)]
  map_smul' a D := by
    change ∑ i, trace k X (cat k X (a • (D i).val) (deriv k i p)) =
      a • ∑ i, trace k X (cat k X (D i).val (deriv k i p))
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul (cat k X), LinearMap.smul_apply, map_smul (trace k X)]

theorem tangent_value (p : Poly k X) (D : X → augmented k X) :
    tangent p D = trace k X (variation (fun i => (D i).val) p) :=
  (variation_trace (fun i => (D i).val) p).symm

/-- Products a(b ∂ᵢp)c with a in the augmentation ideal. -/
def cyclicSandwich (p : Poly k X) : Set (Cyc k X) :=
  {z | ∃ (i : X) (a : augmented k X) (b c : Poly k X),
    z = trace k X (cat k X (cat k X (cat k X a.val b) (deriv k i p)) c)}

theorem tangent_eq_sandwich (p : Poly k X) :
    LinearMap.range (tangent p) = Submodule.span k (cyclicSandwich p) := by
  classical
  ext z
  constructor
  · rintro ⟨D,rfl⟩
    change (∑ i, trace k X (cat k X (D i).val (deriv k i p))) ∈ _
    apply Submodule.sum_mem
    intro i _
    apply Submodule.subset_span
    refine ⟨i, D i, word k [], word k [], ?_⟩
    rw [cat_empty_right, cat_empty_right]
  · intro hz
    suffices Submodule.span k (cyclicSandwich p) ≤ LinearMap.range (tangent p) from this hz
    apply Submodule.span_le.mpr
    rintro _ ⟨i,a,b,c,rfl⟩
    have h₀ : a.val [] = 0 := a.property
    let d : augmented k X := ⟨cat k X c (cat k X a.val b), by
      change cat k X c (cat k X a.val b) [] = 0
      rw [cat_const, cat_const, h₀, zero_mul, mul_zero]⟩
    let D : X → augmented k X := fun j => if j = i then d else 0
    refine ⟨D,?_⟩
    change (∑ j, trace k X (cat k X (D j).val (deriv k j p))) = _
    rw [Finset.sum_eq_single i]
    · simp only [D, if_pos rfl, d]
      exact (trace_sandwich (cat k X a.val b) (deriv k i p) c).symm
    · intro j _ hji
      simp [D, hji]
    · intro h
      exact False.elim (h (Finset.mem_univ i))

#print axioms cat_const
#print axioms tangent_value
#print axioms tangent_eq_sandwich

end HigherReconstruction.Moser
