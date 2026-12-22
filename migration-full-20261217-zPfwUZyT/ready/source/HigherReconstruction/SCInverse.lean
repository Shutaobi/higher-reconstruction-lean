import HigherReconstruction.SCJets

/-!
# The one-variable inverse substitution, without a formal inverse as hypothesis
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Single
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open Chain Weights
open scoped Classical
variable {k J K : Type} [Field k]

open Substitution KY

theorem line_inverse {b : Line k} (h : Van 1 b) (h₁ : c k [()] b ≠ 0) :
    ∃ F : Line k ≃ₐ[k] Line k, F (z k) = b := by
  let d := c k [()] b
  let e := d⁻¹ • z k
  have hb : ∀ i : Unit, Van 1 ((fun _ : Unit => b) i) := fun _ => h
  have he : ∀ i : Unit, Van 1 ((fun _ : Unit => e) i) :=
    fun _ => van_smul d⁻¹ (letter_order k ())
  let B := hom hb
  let E := hom he
  have hB : B (z k) = b := hom_letter hb ()
  have hE : E (z k) = d⁻¹ • z k := hom_letter he ()
  have hgap : Van 2 (d • z k - b) := by
    apply line_two ((van_smul d (letter_order k ())).sub h)
    rw [map_sub,map_smul,c_letter,if_pos rfl,smul_eq_mul,mul_one]
    exact sub_self d
  have hBE : Function.Bijective (B.comp E) := by
    apply tangent
    intro a
    cases a
    change Van 2 (z k - B (E (z k)))
    have hv := van_smul d⁻¹ hgap
    rw [smul_sub,inv_smul_smul₀ (show d ≠ 0 from h₁)] at hv
    rw [hE,map_smul,hB]
    exact hv
  have hEB : Function.Bijective (E.comp B) := by
    apply tangent
    intro a
    cases a
    change Van 2 (z k - E (B (z k)))
    have hv := order_map E hgap
    rw [map_sub,map_smul,hE,smul_inv_smul₀ (show d ≠ 0 from h₁)] at hv
    rw [hB]
    exact hv
  have hbij : Function.Bijective B := by
    constructor
    · intro x y hxy
      exact hEB.1 (congrArg E hxy)
    · intro u
      obtain ⟨v,hv⟩ := hBE.2 u
      exact ⟨E v,hv⟩
  exact ⟨AlgEquiv.ofBijective B hbij,hB⟩

#print axioms line_inverse
end HigherReconstruction.PCDual.GZ.Jacobi.Single
