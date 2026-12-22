import HigherReconstruction.GSIsomorphism

/-!
# Lifting a fixed quotient isomorphism and lifting through a chosen presentation
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

variable {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

variable {K : Type u} [Fintype J] [Fintype K] {W : Series k J} {U : Series k K}

/-- General §7.3 case. The target presentation can be the chosen homogeneous one.
No compatibility with a grading is required of the algebra isomorphism. -/
theorem presentation_lift (h : Normal (bouquet J) W)
    (φ : JacRing W ≃ₐ[k] A) (q : MinPres k K A) :
    ∃ F : Free k J ≃ₐ[k] Free k K,
      (∀ x, q.ρ (F x) = φ (πFree W x)) ∧
      (∀ n x, Van n (F x) ↔ Van n x) ∧
      (∀ x, (asFormal x).val ∈ jac (order J) W ↔ q.ρ (F x) = 0) := by
  let p := (jacPres h).transport φ
  have hs := (jacPres h).sep_transport φ (sep_jac h)
  refine ⟨p.equiv q hs,p.equiv_value q hs,p.equiv_order q hs,?_⟩
  intro x
  rw [p.equiv_value,←jac_ker]
  change πFree W x = 0 ↔ φ (πFree W x) = 0
  exact ⟨fun hx => by rw [hx,map_zero],fun hx => φ.injective (hx.trans (map_zero φ).symm)⟩

/-- Corollary 7.2 case. The actual chosen isomorphism of the quotient algebras is
lifted at this stage; the later Moser adjustment need not preserve it. -/
theorem jac_lift (h : Normal (bouquet J) W) (g : Normal (bouquet K) U)
    (φ : JacRing W ≃ₐ[k] JacRing U) :
    ∃ F : Free k J ≃ₐ[k] Free k K,
      (∀ x, πFree U (F x) = φ (πFree W x)) ∧
      (∀ n x, Van n (F x) ↔ Van n x) ∧
      (∀ x, (asFormal x).val ∈ jac (order J) W ↔
        (asFormal (F x)).val ∈ jac (order K) U) := by
  obtain ⟨F,hF,hb,hk⟩ := presentation_lift h φ (jacPres g)
  exact ⟨F,hF,hb,fun x => (hk x).trans (jac_ker _)⟩

theorem h0_lift (G : Gamma (bouquet J) W)
    (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] A) (q : MinPres k K A) :
    ∃ F : Free k J ≃ₐ[k] Free k K,
      (∀ x, q.ρ (F x) = φ ((h0 G).symm (πFree W x))) ∧
      (∀ n x, Van n (F x) ↔ Van n x) ∧
      (∀ x, (asFormal x).val ∈ jac (order J) W ↔ q.ρ (F x) = 0) :=
  presentation_lift G.normal ((h0 G).symm.trans φ) q

#print axioms jac_lift
#print axioms h0_lift
end HigherReconstruction.PCDual.GZ.Jacobi
