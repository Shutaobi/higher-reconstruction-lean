import HigherReconstruction.D5LowY

/-!
# Cancelling the evaluated Jacobian modulo t²²

The reduction of that Jacobian is computed from the actual linear
coefficients of the substitution. With a left inverse of this linear
jet, the cancellation is formalized by induction modulo powers of t;
no power-series inverse matrix is postulated.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal
namespace Singular

open MvPowerSeries (X)
open V
open scoped BigOperators
set_option maxRecDepth 8192
variable {K : Type*} [Field K]

local notation "𝕋" => (X t : S K)
local notation "𝕐" => (X y : S K)
local notation "C₁" => PowerSeries.C

local instance : Fintype V := Fintype.ofList [t,y,z,x] (by intro i; cases i <;> simp)

def evaluatedJacobian (φ : S K →ₐ[K] S K) (c' : K) (i j : V) : O K :=
  singSection c' (deriv i (φ (X j)))

def linearJet (φ : S K →ₐ[K] S K) (i j : V) : K :=
  MvPowerSeries.coeff (Finsupp.single i 1) (φ (X j))

/-- Rows are differentiating coordinates, columns are coordinate images.
The coefficient of x_i in φ(x_j) reduces the actual section Jacobian. -/
theorem constant_Jacobian [CharZero K] (φ : S K →ₐ[K] S K) (c' : K) (i j : V) :
    PowerSeries.constantCoeff (evaluatedJacobian φ c' i j) = linearJet φ i j := by
  rw [evaluatedJacobian,← PowerSeries.coeff_zero_eq_constantCoeff,section_coeff_low c' 0 (by decide)]
  rw [Finsupp.single_zero,coeff_deriv]
  simp [linearJet]

def leftInvertibleJet (φ : S K →ₐ[K] S K) : Prop :=
  ∃ L : V → V → K, ∀ i j : V, ∑ q : V, L i q * linearJet φ q j = if j=i then 1 else 0

theorem sum_V {A : Type*} [AddCommMonoid A] (a : V → A) :
    ∑ j : V, a j = a t + a y + a z + a x := by
  have h : (Finset.univ : Finset V) = {t,y,z,x} := by
    ext j; cases j <;> simp
  rw [h]
  simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,reduceCtorEq,false_or,
    not_false_eq_true,Finset.sum_singleton]
  ac_rfl

theorem evaluated_chain_sum [CharZero K] {u : S K} {φ : S K →ₐ[K] S K}
    (hu : IsUnit u) {c c' : K}
    (he : u*φ (H_c c) - H_c c' ∈ (ordinary K)^23) (i : V) :
    ∑ j : V, evaluatedJacobian φ c' i j * singSection c' (φ (deriv j (H_c c))) ∈
      (tIdeal K)^22 := by
  rw [sum_V]
  exact evaluated_chain_ideal hu he i

/-- Invert I plus a matrix with entries in (t), on any finite t-jet.
This proof needs only powers of ideals, not convergence or any choice
of a full inverse matrix. -/
theorem cancel_reduces_identity (A : V → V → O K) (v : V → O K)
    (hA : ∀ i j : V, PowerSeries.constantCoeff (A i j) = if j=i then 1 else 0)
    (N : ℕ) (hAv : ∀ i : V, ∑ j : V, A i j*v j ∈ (tIdeal K)^N) :
    ∀ i : V, v i ∈ (tIdeal K)^N := by
  let M (i j : V) : O K := A i j - (if j=i then 1 else 0)
  have hM (i j : V) : M i j ∈ tIdeal K := by
    rw [tIdeal,Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
    unfold M
    rw [map_sub,hA]
    split <;> simp
  have extract (i : V) : v i = (∑ j : V, A i j*v j) - ∑ j : V, M i j*v j := by
    rw [← Finset.sum_sub_distrib]
    have he (j : V) : A i j*v j - M i j*v j = if j=i then v j else 0 := by
      dsimp only [M]
      split <;> ring
    simp only [he,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have grow : ∀ n : ℕ, n≤N → ∀ i : V, v i ∈ (tIdeal K)^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn i
      have hv := ih (by omega)
      have hm : ∑ j : V, M i j*v j ∈ (tIdeal K)^(n+1) := by
        rw [pow_succ']
        exact Submodule.sum_mem _ (fun j _ => Ideal.mul_mem_mul (hM i j) (hv j))
      rw [extract i]
      exact Ideal.sub_mem _ (Ideal.pow_le_pow_right hn (hAv i)) hm
  exact grow N le_rfl

/-- Algebraic reduction of the full linear system. Only the actual
linear jet needs a left inverse over K. -/
theorem barred_partial_ideal [CharZero K] {u : S K} {φ : S K →ₐ[K] S K}
    (hu : IsUnit u) (hLin : leftInvertibleJet φ) {c c' : K}
    (he : u*φ (H_c c) - H_c c' ∈ (ordinary K)^23) (j : V) :
    singSection c' (φ (deriv j (H_c c))) ∈ (tIdeal K)^22 := by
  obtain ⟨L,hL⟩ := hLin
  let A (i j : V) : O K := ∑ k : V, C₁ (L i k)*evaluatedJacobian φ c' k j
  let v (j : V) : O K := singSection c' (φ (deriv j (H_c c)))
  have hA (i j : V) : PowerSeries.constantCoeff (A i j) = if j=i then 1 else 0 := by
    simp only [A,map_sum,map_mul,PowerSeries.constantCoeff_C,constant_Jacobian]
    exact hL i j
  have hAv (i : V) : ∑ j : V, A i j*v j ∈ (tIdeal K)^22 := by
    have heq : (∑ j : V, A i j*v j) =
        ∑ k : V, C₁ (L i k) * (∑ j : V, evaluatedJacobian φ c' k j*v j) := by
      simp only [A,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
    rw [heq]
    exact Submodule.sum_mem _ (fun k _ =>
      Ideal.mul_mem_left _ _ (evaluated_chain_sum hu he k))
  exact cancel_reduces_identity A v hA 22 hAv j

/-- The order of the barred t and the tangent linear invertibility are
the only remaining inputs to the lower-weight Y claim. -/
theorem Y_weight_four_of_contact [CharZero K] {u : S K} {φ : S K →ₐ[K] S K}
    (hu : IsUnit u) (hLin : leftInvertibleJet φ) {c c' : K}
    (ht : (singSection c' (φ 𝕋)).order=1)
    (he : u*φ (H_c c)-H_c c' ∈ (ordinary K)^23) : φ 𝕐 ∈ W 4 :=
  Y_weight_four φ c c' ht
    (order_of_tIdeal 22 (barred_partial_ideal hu hLin he y))
    (order_of_tIdeal 22 (barred_partial_ideal hu hLin he z))

end Singular
end HigherReconstruction.D5Contact.Formal

