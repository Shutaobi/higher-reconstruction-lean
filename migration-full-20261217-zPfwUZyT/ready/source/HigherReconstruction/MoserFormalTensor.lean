import HigherReconstruction.MoserFormalMatrix

/-! The formal flow satisfies the finite polynomial multiplication equations
on the actual finite-dimensional algebra, not just an abstract flow law. -/

noncomputable section
namespace HigherReconstruction.Moser.FormalFlow
open Finset Finset.Nat Matrix
open scoped Matrix PowerSeries

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
variable [Fintype I] [DecidableEq I]

def scalarProduct {S : Type*} [CommRing S] [Algebra k S]
    (b : Module.Basis I k V) (B : V →ₗ[k] V →ₗ[k] V) (x y : I → S) : I → S :=
  fun i => ∑ p, ∑ q, x p * y q * algebraMap k S (b.repr (B (b p) (b q)) i)

omit [DecidableEq I] in
theorem repr_bilinear (b : Module.Basis I k V) (B : V →ₗ[k] V →ₗ[k] V)
    (x y : V) (i : I) :
    b.repr (B x y) i = ∑ p, ∑ q, b.repr x p * b.repr y q * b.repr (B (b p) (b q)) i := by
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_sum,
    smul_smul, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

omit [DecidableEq I] in
theorem vecSeries_product (b : Module.Basis I k V) (B : V →ₗ[k] V →ₗ[k] V)
    (x y : ℕ → V) :
    vecSeries b (binConv B x y) =
      scalarProduct b B (vecSeries b x) (vecSeries b y) := by
  funext i
  apply PowerSeries.ext
  intro n
  simp only [vecSeries, scalarProduct, PowerSeries.algebraMap_apply]
  simp only [PowerSeries.coeff_mk,
    map_sum, binConv, Finsupp.finset_sum_apply]
  simp only [PowerSeries.coeff_mul_C, Algebra.algebraMap_self]
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  conv_lhs =>
    arg 2
    intro a
    rw [repr_bilinear b B]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_mul]
  rfl

theorem matSeries_col (b : Module.Basis I k V) (G : ℕ → Module.End k V) (p : I) :
    (fun i => matSeries b G i p) = vecSeries b (runAt G (b p)) := by
  funext i
  apply PowerSeries.ext
  intro n
  simp only [matSeries, vecSeries, PowerSeries.coeff_mk, runAt,
    LinearMap.toMatrixAlgEquiv_apply]

variable [CharZero k]

theorem backward_scalarProduct (b : Module.Basis I k V) (B : V →ₗ[k] V →ₗ[k] V)
    (D : ℕ → Module.End k V)
    (hD : ∀ n x y, D n (B x y) = B (D n x) y + B x (D n y))
    (p q : I) :
    matSeries b (backward D) *ᵥ vecSeries b (constant (B (b p) (b q))) =
      scalarProduct b B (fun i => matSeries b (backward D) i p)
        (fun i => matSeries b (backward D) i q) := by
  rw [← vecSeries_eval, matSeries_col, matSeries_col, ← vecSeries_product]
  congr 1
  funext n
  rw [← backward_product B D hD]
  unfold binConv
  have hmem : (n, 0) ∈ antidiagonal n := by simp
  rw [Finset.sum_eq_single_of_mem (n, 0) hmem]
  · simp [evalPair, constant]
  · intro a ha hne
    have hz : a.2 ≠ 0 := by
      intro h
      apply hne
      rw [mem_antidiagonal, h, add_zero] at ha
      exact Prod.ext ha h
    simp [evalPair, constant, hz]

#print axioms backward_scalarProduct
end HigherReconstruction.Moser.FormalFlow
