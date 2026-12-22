import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Abel

/-! The augmentation condition of an ordinary multivariate polynomial
is a literal span-membership statement for every coefficient test. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation

universe u v w
variable {σ : Type u} {R : Type v} [CommRing R]
variable {S : Type w} [CommRing S] [Algebra R S]

theorem mappedPolynomial_sub_origin_mem_span (f : MvPolynomial σ R →ₐ[R] S)
    (p : MvPolynomial σ R) :
    f p - algebraMap R S ((MvPolynomial.aeval (fun _ : σ => (0 : R))) p) ∈
      Ideal.span (Set.range fun i : σ => f (MvPolynomial.X i)) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hc : f (MvPolynomial.C r) = algebraMap R S r := f.commutes r
    have h0 : (MvPolynomial.aeval (fun _ : σ => (0 : R))) (MvPolynomial.C r) = r :=
      MvPolynomial.aeval_C _ _
    rw [hc, h0, sub_self]
    exact Ideal.zero_mem _
  | add p q hp hq =>
    simp only [map_add]
    rw [show f p + f q -
        (algebraMap R S ((MvPolynomial.aeval (fun _ : σ => (0 : R))) p) +
         algebraMap R S ((MvPolynomial.aeval (fun _ : σ => (0 : R))) q)) =
        (f p - algebraMap R S ((MvPolynomial.aeval (fun _ : σ => (0 : R))) p)) +
        (f q - algebraMap R S ((MvPolynomial.aeval (fun _ : σ => (0 : R))) q)) by abel]
    exact Ideal.add_mem _ hp hq
  | mul_X p i _ =>
    simp only [map_mul, MvPolynomial.aeval_X, mul_zero, map_zero, sub_zero]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

#print axioms mappedPolynomial_sub_origin_mem_span
end AffinePresentation
