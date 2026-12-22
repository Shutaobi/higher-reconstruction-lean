import HigherReconstruction.SCRecognized
import HigherReconstruction.SCZero

/-!
# Four single-curve forms: H⁰ identifies the entire completed model
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Single
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open Chain Weights
open scoped Classical
variable {k J K : Type} [Field k]

open Ordinary
variable [Fintype J] [Fintype K]

theorem zero_recognized [CharZero k] : Recognized (0 : Line k) := by
  refine ⟨zero_normal k Unit,?_⟩
  intro J _ W h φ
  let ψ : JacRing W ≃ₐ[k] Line k := φ.trans (zeroQuotient k Unit).symm
  exact ⟨line_right h ψ,fun G H => line_iso G H ψ⟩

theorem four [CharZero k] (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k) :
    (∀ r : ℕ, 1 ≤ r → Recognized (odd k r)) ∧
    Recognized (plain k) ∧ Recognized (cubic k) ∧ Recognized (0 : Line k) := by
  obtain ⟨a,b,c⟩ := divisor_forms ch nul
  exact ⟨a,b,c,zero_recognized⟩

theorem model {u : Free k K} (h : Recognized u) {W : Series k J}
    (G : Gamma (bouquet J) W) (H : Gamma (bouquet K) (bare u))
    (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] (Coh.algebra H.dg).carrier.T) :
    Right (potential G.normal) u ∧ Nonempty (Extension.Iso G H) := by
  obtain ⟨e,he⟩ := h.2 G.normal (((h0 G).symm.trans φ).trans (h0 H))
  exact ⟨e,he G H⟩

#print axioms zero_recognized
#print axioms four
#print axioms model
end HigherReconstruction.PCDual.GZ.Jacobi.Single
