import HigherReconstruction.HRFormsCross
import HigherReconstruction.HRFormsComm
import HigherReconstruction.HRFormsSelected
import HigherReconstruction.OddRoofSymUnsign

/-! The sign of a simultaneous permutation after extension is that of
the total degrees p+e.  The crossing exponent changes by the mixed
summands of the inversion count, checked pair-by-pair. -/
noncomputable section
namespace HigherReconstruction.HRForms
open OddRoof.DiscChart.Weight
open OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym
open Finset Equiv
variable {k : Type} [Field k] {r n : ℕ}
set_option maxHeartbeats 1200000

private def mixed (p e : Fin r → ℤ) (π : Perm (Fin r)) (i j : Fin r) : ℤ :=
  if i < j ∧ π j < π i then e (π i) * p (π j) else 0

theorem crossing_relabel (p e : Fin r → ℤ) (π : Perm (Fin r)) :
    crossing p e = ∑ i, ∑ j, if π i < π j then e (π i) * p (π j) else 0 := by
  simp only [crossing,post,mul_sum,mul_ite,mul_zero]
  rw [← Equiv.sum_comp π (fun i => ∑ j, if i < j then e i * p j else 0)]
  refine sum_congr rfl fun i _ => ?_
  exact (Equiv.sum_comp π (fun j => if π i < j then e (π i)*p j else 0)).symm

theorem crossing_mixed (p e : Fin r → ℤ) (π : Perm (Fin r)) :
    crossing p e + (∑ i, ∑ j, mixed p e π i j) =
      crossing (p ∘ π) (e ∘ π) + (∑ i, ∑ j, mixed e p π i j) := by
  rw [crossing_relabel p e π,sum_comm (f:=mixed e p π)]
  simp only [crossing,post,Function.comp_apply,mul_sum,mul_ite,mul_zero,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he : π i = π j ↔ i = j := π.injective.eq_iff
  unfold mixed
  split_ifs <;> first | omega | ring

theorem inversions_total (p e : Fin r → ℤ) (π : Perm (Fin r)) :
    inversions (p+e) π = inversions p π + inversions e π +
      (∑ i, ∑ j, mixed p e π i j) + (∑ i, ∑ j, mixed e p π i j) := by
  simp only [inversions,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [tick,mixed,Pi.add_apply]
  split <;> ring

theorem crossing_sign (k : Type) [Field k] (p e : Fin r → ℤ) (π : Perm (Fin r)) :
    χ k (crossing p e) * χ k (inversions p π) * χ k (inversions e π) =
      χ k (inversions (p+e) π) * χ k (crossing (p ∘ π) (e ∘ π)) := by
  rw [← sign_sum,← sign_sum,← sign_sum]
  apply sign_congr
  have hc := crossing_mixed p e π
  have ht := inversions_total p e π
  omega

theorem prod_swap (a : Fin r → Forms k n) (e : Fin r → ℤ)
    (ha : ∀ i, Hom (e i) (a i)) (u v : Fin r) (h : v.val = u.val+1) :
    (List.ofFn a).prod = χ k (e u * e v) • (List.ofFn (a ∘ swap u v)).prod := by
  obtain ⟨l,t,hl,ht⟩ := decode a u v h
  rw [hl,ht,List.prod_append,List.prod_append,List.prod_cons,List.prod_cons,
    List.prod_cons,List.prod_cons,← mul_assoc (a u) (a v),← mul_assoc (a v) (a u),
    (ha u).comm (ha v),smul_mul_assoc,mul_smul_comm]

theorem prod_perm (a : Fin r → Forms k n) (e : Fin r → ℤ)
    (ha : ∀ i, Hom (e i) (a i)) (π : Perm (Fin r)) :
    (List.ofFn a).prod = χ k (inversions e π) • (List.ofFn (a ∘ π)).prod := by
  revert a e
  induction π using adjacent_induction with
  | base =>
    intro a e _
    rw [inversions_id,show χ k 0 = 1 by simp [χ],one_smul]
    rfl
  | step π u v h ih =>
    intro a e ha
    have t := ih (a ∘ swap u v) (e ∘ swap u v) (fun i => ha _)
    have eq : (a ∘ swap u v) ∘ (swap u v * π) = a ∘ π := by funext i; simp
    rw [eq] at t
    rw [prod_swap a e ha u v h,t,← mul_smul,total_swap k e π u v h]

#print axioms crossing_mixed
#print axioms inversions_total
#print axioms crossing_sign
#print axioms prod_perm
end HigherReconstruction.HRForms

namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open Grid.Sym Equiv
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W r n : ℕ}

theorem row_permutation (T : Series P W) (hs : Swap T)
    (p e : Fin r → ℤ) (π : Perm (Fin r))
    (x : ∀ i, Weight.Pos k I W (p i+1)) (a : Fin r → Forms k n)
    (ha : ∀ i, Hom (e i) (a i)) :
    HRForms.atom p e (eval T (List.ofFn (fun i => (p i,(x i).val)))) a =
      Weight.χ k (inversions (p+e) π) •
        HRForms.atom (p ∘ π) (e ∘ π)
          (eval T (List.ofFn (fun i => (p (π i),(x (π i)).val)))) (a ∘ π) := by
  have ht := eval_perm T hs π (fun i => (p i,(x i).val)) (fun i => (x i).property)
  rw [HRForms.atom,HRForms.atom,ht,prod_perm a e ha π,← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul,← mul_smul,← mul_smul,← mul_smul,crossing_sign]
  rfl

#print axioms row_permutation
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
