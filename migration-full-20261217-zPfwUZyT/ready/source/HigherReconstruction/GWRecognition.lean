import HigherReconstruction.GWPresentation

/-!
# Right equivalence from a fixed homogeneous presentation and the Moser jet criterion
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

namespace Weights
open Chain
variable {w : J → ℕ}

variable {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

variable {K L : Type u} [Fintype J] [Fintype K] [Fintype L] [CharZero k]
    {W : Series k J} {V : Series k L}

/-- The existence of a compatible jet transporter is the only Moser input.
The resulting automorphism is not required to induce the original H⁰ isomorphism. -/
theorem recognize (G : Gamma (bouquet J) W) (H : Gamma (bouquet L) V)
    (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] A)
    (ψ : (Coh.algebra H.dg).carrier.T ≃ₐ[k] A)
    (q : MinPres k K A) {ω : K → ℕ} (hw : ∀ a, 0 < ω a)
    (hq : Homogeneous ω (kernel q)) (criterion : JetCriterion k K) :
    Right (potential G.normal) (potential H.normal) := by
  obtain ⟨F,E,_,_,hn,hm,h₁,h₂⟩ := lift_common G H φ ψ q
  refine conjugated _ _ F E ?_
  apply tower_of_homogeneous criterion hw
  · exact ((minimal_iff (F (potential G.normal))).mp hn).mono (show 2 ≤ 3 by decide)
  · exact ((minimal_iff (E (potential H.normal))).mp hm).mono (show 2 ≤ 3 by decide)
  · exact h₁.trans h₂.symm
  · rwa [h₁]

theorem recognize_graded (G : Gamma (bouquet J) W) (H : Gamma (bouquet L) V)
    (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] A)
    (ψ : (Coh.algebra H.dg).carrier.T ≃ₐ[k] A)
    (q : MinPres k K A) {ω : K → ℕ} (hw : ∀ a, 0 < ω a)
    (hq : DegreeCompatible ω q) (criterion : JetCriterion k K) :
    Right (potential G.normal) (potential H.normal) :=
  recognize G H φ ψ q hw (kernel_homogeneous q hq) criterion

theorem quotient_recognition (h : Normal (bouquet J) W) (g : Normal (bouquet L) V)
    (φ : JacRing W ≃ₐ[k] JacRing V) {ω : L → ℕ} (hw : ∀ a, 0 < ω a)
    (hq : Homogeneous ω (jac (order L) V)) (criterion : JetCriterion k L) :
    Right (potential h) (potential g) := by
  obtain ⟨F,_,_,hn,hk⟩ := transformed h φ (jacPres g)
  have he : jac (order L) (asFormal (F (potential h))).val = jac (order L) V := by
    rw [hk,←inSeries_J,kernel]
    apply congrArg inSeries
    apply Submodule.ext
    intro x
    exact jac_ker x
  refine conjugated _ _ F AlgEquiv.refl ?_
  apply tower_of_homogeneous criterion hw
  · exact ((minimal_iff (F (potential h))).mp hn).mono (show 2 ≤ 3 by decide)
  · exact ((minimal_iff (potential g)).mp g).mono (show 2 ≤ 3 by decide)
  · exact he
  · rwa [he]

#print axioms recognize
#print axioms recognize_graded
#print axioms quotient_recognition
end Weights
end HigherReconstruction.PCDual.GZ.Jacobi
