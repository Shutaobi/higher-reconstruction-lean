import HigherReconstruction.GCTheorem
import HigherReconstruction.GCNormal

/-!
# Reduction of the recognition problem to equality of ideals in the fixed coordinates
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

namespace Chain
open Substitution
variable {K : Type u} [Fintype J] [Fintype K]

variable {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

omit [Fintype J] in
theorem inSeries_J (W : Series k J) :
    inSeries (Jsub W) = jac (order J) W := by
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    exact hy
  · intro P hp
    exact ⟨(⟨P,hp.1⟩ : Formal k J),hp,rfl⟩

def kernel (q : MinPres k K A) : Submodule k (Series k K) :=
  inSeries (LinearMap.ker q.ρ.toLinearMap)

theorem transformed {W : Series k J} (h : Normal (bouquet J) W)
    (φ : JacRing W ≃ₐ[k] A) (q : MinPres k K A) :
    ∃ F : Free k J ≃ₐ[k] Free k K,
      (∀ x, q.ρ (F x) = φ (πFree W x)) ∧
      (∀ n x, Van n (F x) ↔ Van n x) ∧
      Normal (bouquet K) (asFormal (F (potential h))).val ∧
      jac (order K) (asFormal (F (potential h))).val = kernel q := by
  obtain ⟨F,hv,ho,hk⟩ := presentation_lift h φ q
  refine ⟨F,hv,ho,transport_normal h F,?_⟩
  rw [←inSeries_J,kernel]
  apply congrArg inSeries
  apply Submodule.ext
  intro y
  obtain ⟨x,rfl⟩ := F.surjective y
  exact (change_jacobian F (potential h) x).trans (hk x)

theorem lift_common {L : Type u} [Fintype L] {W : Series k J} {V : Series k L}
    (G : Gamma (bouquet J) W) (H : Gamma (bouquet L) V)
    (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] A)
    (ψ : (Coh.algebra H.dg).carrier.T ≃ₐ[k] A)
    (q : MinPres k K A) :
    ∃ (F : Free k J ≃ₐ[k] Free k K) (E : Free k L ≃ₐ[k] Free k K),
      (∀ x, q.ρ (F x) = φ ((h0 G).symm (πFree W x))) ∧
      (∀ x, q.ρ (E x) = ψ ((h0 H).symm (πFree V x))) ∧
      Normal (bouquet K) (asFormal (F (potential G.normal))).val ∧
      Normal (bouquet K) (asFormal (E (potential H.normal))).val ∧
      jac (order K) (asFormal (F (potential G.normal))).val = kernel q ∧
      jac (order K) (asFormal (E (potential H.normal))).val = kernel q := by
  obtain ⟨F,hF,_,hn,hk⟩ := transformed G.normal ((h0 G).symm.trans φ) q
  obtain ⟨E,hE,_,hm,hl⟩ := transformed H.normal ((h0 H).symm.trans ψ) q
  exact ⟨F,E,hF,hE,hn,hm,hk,hl⟩

#print axioms transformed
#print axioms lift_common
end Chain
end HigherReconstruction.PCDual.GZ.Jacobi
