import HigherReconstruction.MoserAffineZariski
import Mathlib.Algebra.MvPolynomial.Eval

/-! Same-field evaluation witnesses for the frozen affine coordinates.
The variable, polynomial, ideal and point are unchanged. These are
the two membership readings needed before a stock Nullstellensatz can
be applied. No Nullstellensatz or algebraic-closure input is assumed. -/
noncomputable section
namespace HigherReconstruction.Moser.AffineZariski
universe u v
variable {k : Type u} [Field k] {σ : Type v}

theorem originalAffine_aeval_eq_eval21 (x : σ → k) (p : MvPolynomial σ k) :
    MvPolynomial.aeval x p = MvPolynomial.eval x p :=
  congrArg (fun f : MvPolynomial σ k →+* k => f p) (MvPolynomial.coe_aeval_eq_eval x)

theorem originalAffine_zeroSetIdeal_mem_aeval21
    (J : Ideal (MvPolynomial σ k)) (x : σ → k) :
    x ∈ zeroSet (J : Set (MvPolynomial σ k)) ↔
      ∀ p ∈ J, MvPolynomial.aeval x p = 0 := by
  constructor
  · intro h p hp
    exact (originalAffine_aeval_eq_eval21 x p).trans (h p hp)
  · intro h p hp
    exact (originalAffine_aeval_eq_eval21 x p).symm.trans (h p hp)

theorem originalAffine_vanishIdeal_mem_aeval21
    (A : Set (σ → k)) (p : MvPolynomial σ k) :
    p ∈ vanishIdeal A ↔ ∀ x ∈ A, MvPolynomial.aeval x p = 0 := by
  rw [mem_vanish]
  constructor
  · intro h x hx
    exact (originalAffine_aeval_eq_eval21 x p).trans (h x hx)
  · intro h x hx
    exact (originalAffine_aeval_eq_eval21 x p).symm.trans (h x hx)

#print axioms originalAffine_aeval_eq_eval21
#print axioms originalAffine_zeroSetIdeal_mem_aeval21
#print axioms originalAffine_vanishIdeal_mem_aeval21
end HigherReconstruction.Moser.AffineZariski
end
