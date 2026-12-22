import HigherReconstruction.ContactSeriesComplete

/-! The contact ODE endpoint on the actual residual algebra k[[x]].
This takes the explicit polynomial-at-each-order coordinate path, not
a pre-existing formal equivalence or a generic ambient algebra. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.Series
open MvPowerSeries Ideal FormalSeriesPartial
open HigherReconstruction.Moser.FormalFlow

variable {k J : Type*} [Field k] [CharZero k] [Fintype J] [DecidableEq J]

theorem residual_contact_of_path
    (a : ℕ → J → S (k:=k) (J:=J)) (b v : ℕ → S (k:=k) (J:=J))
    (F G : S (k:=k) (J:=J)) (d M : ℕ → ℕ)
    (ha : ∀ q i, a q i ∈ coordIdeal k J ^ 2)
    (hb : ∀ q, b q ∈ coordIdeal k J)
    (apoly : ∀ n q, d n < q → ∀ i, a q i ∈ coordIdeal k J ^ n)
    (bpoly : ∀ n q, d n < q → b q ∈ coordIdeal k J ^ n)
    (vpoly : ∀ n q, M n < q → v q ∈ coordIdeal k J ^ n)
    (ode : HigherReconstruction.Moser.FormalFlow.deriv (k:=k) v =
      binConv evalPair (twisted (fun q => vector (a q)) b) v)
    (zero : v 0 = G)
    (one : ∀ n, valueAtOne (fun q => Adic.cut (k:=k) (coordIdeal k J) n (v q)) (M n) =
      Adic.cut (k:=k) (coordIdeal k J) n F) :
    ∃ g : S (k:=k) (J:=J) ≃ₐ[k] S (k:=k) (J:=J), ∃ u : (S (k:=k) (J:=J))ˣ,
      (∀ p x, x ∈ coordIdeal k J ^ p → g x-x ∈ coordIdeal k J ^ (p+1)) ∧
      u.val - 1 ∈ coordIdeal k J ∧ g F * u.val = G := by
  letI : IsAdicComplete (coordIdeal k J) (S (k:=k) (J:=J)) := coordinate_adic_complete
  let P : Adic.Path (k:=k) (coordIdeal k J) F G := {
    D q := vector (a q)
    b := b
    v := v
    d := d
    M := M
    derivation q := vector_leibniz (a q)
    raise q := vector_raises (coordIdeal k J) (a q) (ha q)
    bsmall := hb
    Dpoly := vector_time_bound (coordIdeal k J) a d apoly
    bpoly := bpoly
    vpoly := vpoly
    ode := ode
    zero := zero
    one := one }
  exact Adic.Path.complete_contact P

#print axioms residual_contact_of_path
end HigherReconstruction.ContactFormal.Series
