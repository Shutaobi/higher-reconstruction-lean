import HigherReconstruction.ContactPolyvectorScalar

/-! Project a polynomial-at-each-order even/odd gauge path to the
paper's exact scalar ODE, and integrate it on the residual power series
ring. The input is a path for the explicit Schouten bracket; no
primitive-point identification, L∞ transfer, or gauge-existence
theorem is smuggled into the result. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.Series
open Finset Finsupp MvPowerSeries
open HigherReconstruction.Moser.FormalFlow

variable {k J : Type*} [Field k] [CharZero k] [Fintype J] [DecidableEq J]

omit [CharZero k] in
theorem scalar_gauge_ode
    (ord : Option J → Option J → Prop) [DecidableRel ord]
    (p q : ℕ → Poly k J)
    (v b : ℕ → S (k:=k) (J:=J)) (a : ℕ → J → S (k:=k) (J:=J))
    (even : ∀ t i, p t {i} = 0)
    (p0 : ∀ t, p t ∅ = mon 1 (v t))
    (qa : ∀ t j, q t {Option.some j} = mon 0 (a t j))
    (qb : ∀ t, q t {none} = -(mon 0 (b t)))
    (gauge : ∀ n, ((n+1 : ℕ) : k) • p (n+1) ∅ =
      ∑ s ∈ antidiagonal n, schoutenEvenOdd ord (p s.2) (q s.1) ∅) :
    HigherReconstruction.Moser.FormalFlow.deriv (k:=k) v =
      binConv evalPair (twisted (fun t => vector (a t)) b) v := by
  funext n
  have h := gauge n
  rw [p0] at h
  simp only [scalar_projection ord _ _ (even _) _ _ _ (p0 _) (qa _) (qb _)] at h
  let M : S (k:=k) (J:=J) →ₗ[k] La k J := Finsupp.lsingle 1
  change ((n+1 : ℕ) : k) • M (v (n+1)) =
    ∑ s ∈ antidiagonal n, M (vector (a s.1) (v s.2) + b s.1 * v s.2) at h
  rw [← map_smul, ← map_sum] at h
  have hin : Function.Injective M := Finsupp.single_injective 1
  exact hin h

omit [CharZero k] in
theorem weighted_vector_order (M : ℕ) (hM : 1 < M) (f : S (k:=k) (J:=J))
    (w : ∀ d, coeff d f ≠ 0 → 0 < ((M : ℤ)-1)*((d.degree : ℤ)-1)) :
    f ∈ coordIdeal k J ^ 2 := by
  apply order_coordIdeal
  apply MvPowerSeries.nat_le_order
  intro d hd
  by_contra! h
  have he := weight_vector M d.degree (w d h) hM
  omega

omit [CharZero k] in
theorem weighted_euler_order (M : ℕ) (f : S (k:=k) (J:=J))
    (w : ∀ d, coeff d f ≠ 0 → 0 < ((M : ℤ)-1)*(d.degree : ℤ)) :
    f ∈ coordIdeal k J := by
  rw [← pow_one (coordIdeal k J)]
  apply order_coordIdeal
  apply MvPowerSeries.nat_le_order
  intro d hd
  by_contra! h
  have he := weight_euler M d.degree (w d h)
  omega

theorem residual_contact_of_gauge_path
    (ord : Option J → Option J → Prop) [DecidableRel ord]
    (p q : ℕ → Poly k J) (v b : ℕ → S (k:=k) (J:=J)) (a : ℕ → J → S (k:=k) (J:=J))
    (W : ℕ) (hW : 1 < W)
    (F G : S (k:=k) (J:=J)) (d M : ℕ → ℕ)
    (even : ∀ t i, p t {i} = 0)
    (p0 : ∀ t, p t ∅ = mon 1 (v t))
    (qa : ∀ t j, q t {Option.some j} = mon 0 (a t j))
    (qb : ∀ t, q t {none} = -(mon 0 (b t)))
    (gauge : ∀ n, ((n+1 : ℕ) : k) • p (n+1) ∅ =
      ∑ s ∈ antidiagonal n, schoutenEvenOdd ord (p s.2) (q s.1) ∅)
    (aw : ∀ t j e, coeff e (a t j) ≠ 0 → 0 < ((W : ℤ)-1)*((e.degree : ℤ)-1))
    (bw : ∀ t e, coeff e (b t) ≠ 0 → 0 < ((W : ℤ)-1)*(e.degree : ℤ))
    (apoly : ∀ n t, d n < t → ∀ j, a t j ∈ coordIdeal k J ^ n)
    (bpoly : ∀ n t, d n < t → b t ∈ coordIdeal k J ^ n)
    (vpoly : ∀ n t, M n < t → v t ∈ coordIdeal k J ^ n)
    (zero : v 0 = G)
    (one : ∀ n, valueAtOne (fun t => Adic.cut (k:=k) (coordIdeal k J) n (v t)) (M n) =
      Adic.cut (k:=k) (coordIdeal k J) n F) :
    ∃ g : S (k:=k) (J:=J) ≃ₐ[k] S (k:=k) (J:=J), ∃ u : (S (k:=k) (J:=J))ˣ,
      (∀ p x, x ∈ coordIdeal k J ^ p → g x-x ∈ coordIdeal k J ^ (p+1)) ∧
      u.val - 1 ∈ coordIdeal k J ∧ g F * u.val = G :=
  residual_contact_of_path a b v F G d M
    (fun t j => weighted_vector_order W hW (a t j) (aw t j))
    (fun t => weighted_euler_order W (b t) (bw t)) apoly bpoly vpoly
    (scalar_gauge_ode ord p q v b a even p0 qa qb gauge) zero one

#print axioms scalar_gauge_ode
#print axioms residual_contact_of_gauge_path
end HigherReconstruction.ContactFormal.Series
