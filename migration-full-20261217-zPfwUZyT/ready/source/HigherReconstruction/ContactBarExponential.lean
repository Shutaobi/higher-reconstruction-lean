import HigherReconstruction.ContactBarTaylorTriangular
import HigherReconstruction.ContactBarVandermonde

/-! Exponentiating the locally defined logarithm recovers the original
normalized bar map. The binomial interpolation path is a finite
polynomial on each vector's nilpotent orbit. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.BarLog
open Polynomial Finset Finset.Nat
open HigherReconstruction.Moser.FormalFlow

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

omit [CharZero k] in
private theorem falling_degree (i : ℕ) : (falling k i).natDegree ≤ i := by
  induction i with
  | zero => simp [falling]
  | succ i hi =>
    rw [falling]
    exact Polynomial.natDegree_mul_le_of_le hi (Polynomial.natDegree_X_sub_C_le _)

omit [CharZero k] in
private theorem binomial_degree (i : ℕ) : (binomial k i).natDegree ≤ i :=
  (Polynomial.natDegree_C_mul_le _ _).trans (falling_degree i)

def vectorCoeff (N : Module.End k V) (q n : ℕ) (x : V) : V :=
  ∑ i ∈ range (q+1), (binomial k i).coeff n • (N^i) x

theorem vectorCoeff_at_zero (N : Module.End k V) (q : ℕ) (x : V) :
    vectorCoeff N q 0 x = x := by
  simpa only [pathAt,vectorCoeff,← Polynomial.coeff_zero_eq_eval_zero,LinearMap.sum_apply,LinearMap.smul_apply,
    Module.End.one_apply] using congrArg (fun F : Module.End k V => F x) (path_zero N q)

omit [CharZero k] in
theorem vectorCoeff_sum (N : Module.End k V) (q : ℕ) (x : V) :
    valueAtOne (fun n => vectorCoeff N q n x) q = pathAt N q 1 x := by
  simp only [valueAtOne, vectorCoeff, pathAt,LinearMap.sum_apply,LinearMap.smul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have h : (binomial k i).natDegree < q+1 :=
    (binomial_degree i).trans_lt (mem_range.mp hi)
  rw [eval_eq_sum_range' h, ← Finset.sum_smul]
  simp

theorem vectorCoeff_differential (N : Module.End k V) (q : ℕ) (x : V)
    (hx : ∀ i, q < i → (N^i) x = 0) (n : ℕ) :
    ((n+1 : ℕ):k) • vectorCoeff N q (n+1) x =
      logAt N q (vectorCoeff N q n x) := by
  let A : ℕ → Module.End k V := fun i =>
    if i ≤ q then (binomial k i).derivative.eval 0 • N^i else 0
  let B : ℕ → Module.End k V := fun i =>
    if i ≤ q then (binomial k i).coeff n • N^i else 0
  have hA : ∀ i, q < i → A i = 0 := fun i hi => if_neg (not_le_of_gt hi)
  have hB : ∀ i, q < i → B i = 0 := fun i hi => if_neg (not_le_of_gt hi)
  have fA : valueAtOne A q = logAt N q := by
    unfold valueAtOne logAt
    apply Finset.sum_congr rfl
    intro i hi
    exact if_pos (by simpa only [mem_range, Nat.lt_succ_iff] using hi)
  have fB : valueAtOne B q x = vectorCoeff N q n x := by
    simp only [valueAtOne, vectorCoeff, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [B,if_pos (show i ≤ q by simpa only [mem_range, Nat.lt_succ_iff] using hi),LinearMap.smul_apply]
  let P : Module.End k V →ₗ[k] Module.End k V →ₗ[k] Module.End k V := LinearMap.mul k _
  have evalC := valueAtOne_product P A B q q hA hB
  rw [fA] at evalC
  have rhs := congrArg (fun g : Module.End k V => g x) evalC
  change valueAtOne (binConv P A B) (q+q) x =
      (logAt N q) (valueAtOne B q x) at rhs
  rw [fB] at rhs
  rw [← rhs]
  have bound : ∀ i, q < i → binConv P A B i x = 0 := by
    intro i hi
    unfold binConv
    simp only [LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := mem_antidiagonal.mp hj
    dsimp only [A,B]
    split <;> split
    · change (((binomial k j.1).derivative.eval 0 • N^j.1) *
        ((binomial k j.2).coeff n • N^j.2)) x = 0
      simp only [smul_mul_assoc,mul_smul_comm,smul_smul,← pow_add,
        LinearMap.smul_apply, hj', hx i hi,smul_zero]
    all_goals simp [P]
  have ha : valueAtOne (binConv P A B) (q+q) x =
      valueAtOne (fun i => binConv P A B i x) q := by
    rw [valueAtOne_extend (fun i => binConv P A B i x) q (q+q) (by omega) bound]
    simp [valueAtOne,LinearMap.sum_apply]
  rw [ha]
  simp only [vectorCoeff,Finset.smul_sum,smul_smul,valueAtOne]
  apply Finset.sum_congr rfl
  intro i hi
  have hp := congrArg (fun s : k[X] => s.coeff n) (derivative_binomial k i)
  simp only [Polynomial.coeff_derivative, Polynomial.finset_sum_coeff, coeff_C_mul] at hp
  rw [Nat.cast_succ, mul_comm (↑n+1:k), hp, Finset.sum_smul]
  unfold binConv
  simp only [LinearMap.sum_apply]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := mem_antidiagonal.mp hj
  have hi' := mem_range.mp hi
  have hj1 : j.1 ≤ q := by omega
  have hj2 : j.2 ≤ q := by omega
  simp only [A,B,if_pos hj1,if_pos hj2]
  change _ = (((binomial k j.1).derivative.eval 0 • N^j.1) *
    ((binomial k j.2).coeff n • N^j.2)) x
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,← pow_add,LinearMap.smul_apply,hj']
  rw [mul_comm ((binomial k j.2).coeff n)]
  rfl

omit [CharZero k] in
private theorem explicit_bound_log (N : Module.End k V) (nil : LocallyNilpotent N)
    (q : ℕ) (x : V) (hx : ∀ i, q < i → (N^i) x = 0) :
    logarithm N nil x = logAt N q x := by
  let r := max (localBound N nil x) q
  rw [logarithm_eq N nil x r (le_max_left _ _)]
  exact (logAt_extend N x q r (le_max_right _ _) hx).symm

omit [CharZero k] in
private theorem orbit_bound_coeff (N : Module.End k V) (q n : ℕ) (x : V)
    (hx : ∀ i, q < i → (N^i) x = 0) :
    ∀ i, q < i → (N^i) (vectorCoeff N q n x) = 0 := by
  intro i hi
  simp only [vectorCoeff,map_sum,map_smul]
  apply Finset.sum_eq_zero
  intro j _
  have h : (N^i) ((N^j) x) = 0 := by
    rw [← Module.End.mul_apply, ← pow_add]
    exact hx (i+j) (by omega)
  rw [h,smul_zero]

theorem coefficient_of_log_exp (N : Module.End k V) (nil : LocallyNilpotent N)
    (q : ℕ) (x : V) (hx : ∀ i, q < i → (N^i) x = 0) (n : ℕ) :
    vectorCoeff N q n x = (n.factorial:k)⁻¹ • (logarithm N nil ^ n) x := by
  induction n with
  | zero => simp [vectorCoeff_at_zero,Module.End.one_apply]
  | succ n ih =>
    have hn : ((n+1 : ℕ):k) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hf : (n.factorial:k) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    apply (smul_right_injective V hn)
    dsimp only
    rw [vectorCoeff_differential N q x hx, ← explicit_bound_log N nil q _ (orbit_bound_coeff N q n x hx),
      ih, map_smul, pow_succ', Module.End.mul_apply, smul_smul, Nat.factorial_succ,Nat.cast_mul]
    congr 1
    field_simp

theorem exponentiate_logarithm (N : Module.End k V) (nil : LocallyNilpotent N)
    (q : ℕ) (x : V) (hx : ∀ i, q < i → (N^i) x = 0) :
    (∑ i ∈ range (q+1), (i.factorial:k)⁻¹ • (logarithm N nil ^ i) x) = (1+N) x := by
  have e := vectorCoeff_sum N q x
  rw [valueAtOne] at e
  simp only [coefficient_of_log_exp N nil q x hx] at e
  have h := path_nat_local N q 1 x hx
  simp only [Nat.cast_one,pow_one] at h
  exact e.trans h

theorem logarithm_is_locally_nilpotent (N : Module.End k V) (nil : LocallyNilpotent N) :
    LocallyNilpotent (logarithm N nil) := by
  intro x
  obtain ⟨q,hq⟩ := nil x
  refine ⟨q,?_⟩
  intro n hn
  have hf : (n.factorial:k) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have zd : vectorCoeff N q n x = 0 := by
    unfold vectorCoeff
    apply Finset.sum_eq_zero
    intro i hi
    have hd := (binomial_degree (k:=k) i).trans_lt
      (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hi)) hn)
    rw [coeff_eq_zero_of_natDegree_lt hd,zero_smul]
  rw [coefficient_of_log_exp N nil q x hq] at zd
  exact (smul_eq_zero.mp zd).resolve_left (inv_ne_zero hf)

open HigherReconstruction.BarTriangular
open scoped TensorProduct

theorem normalized_taylor_gauge {B : Type*} (f : List B → Letters k B)
    (u : Letters k B →ₗ[k] Letters k B) (e : B → ℕ) (l : ℕ)
    (hu : ∀ a, f [a] = u (Finsupp.single a 1)) (hp : UnaryPositive e u)
    (he : ∀ i, e i ≤ l) (d d' : Module.End k (Words k B))
    (hmap : (expand f).comp d = d'.comp (expand f)) :
    let N := expand f - 1
    let nil : LocallyNilpotent N := triangular_locally_nilpotent N e l he (taylor_triangular e f u hu hp)
    let L := logarithm N nil
    LocallyNilpotent L ∧
      (∀ x, deconcat (L x) = TensorProduct.map L 1 (deconcat x) + TensorProduct.map 1 L (deconcat x)) ∧
      (∀ x q, (∀ i, q < i → (N^i) x = 0) →
        (∑ i ∈ range (q+1), (i.factorial:k)⁻¹ • (L^i) x) = expand f x) ∧
      (∀ x q r, (∀ i, q < i → (N^i) (d x) = 0) → (∀ i, r < i → (N^i) x = 0) →
        (∑ i ∈ range (q+1), (i.factorial:k)⁻¹ • (L^i) (d x)) =
          d' (∑ i ∈ range (r+1), (i.factorial:k)⁻¹ • (L^i) x)) := by
  let N := expand f - 1
  let nil : LocallyNilpotent N := triangular_locally_nilpotent N e l he (taylor_triangular e f u hu hp)
  let L := logarithm N nil
  have ex : ∀ x q, (∀ i, q < i → (N^i) x = 0) →
      (∑ i ∈ range (q+1), (i.factorial:k)⁻¹ • (L^i) x) = expand f x := by
    intro x q hq
    rw [exponentiate_logarithm N nil q x hq]
    have h : 1 + N = expand f := by dsimp [N]; abel
    rw [h]
  refine ⟨logarithm_is_locally_nilpotent N nil, normalized_taylor_log e f u hu hp l he, ex,?_⟩
  intro x q r hq hr
  rw [ex (d x) q hq, ex x r hr]
  exact congrArg (fun P : Module.End k (Words k B) => P x) hmap

#print axioms normalized_taylor_gauge
#print axioms exponentiate_logarithm
#print axioms vectorCoeff_differential
end HigherReconstruction.ContactFormal.BarLog
