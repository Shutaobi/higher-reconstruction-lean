import HigherReconstruction.SCForms

/-!
# Weight witnesses imply the right-equivalence and actual Ginzburg conclusions
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Single
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open Chain Weights
open scoped Classical
variable {k J K : Type} [Field k]

variable [Fintype J] [Fintype K] [CharZero k]

def Recognized (u : Free k K) : Prop :=
  Normal (bouquet K) (bare u) ∧
  ∀ {J : Type} [Fintype J] {W : Series k J} (h : Normal (bouquet J) W),
    (JacRing W ≃ₐ[k] JacRing (bare u)) →
      Right (potential h) u ∧
      ∀ (G : Gamma (bouquet J) W) (H : Gamma (bouquet K) (bare u)), Nonempty (Extension.Iso G H)

theorem weighted_recognized {u : Free k K} {w : K → ℕ} {m : ℕ} (h : Weighted u w m)
    (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k) : Recognized u := by
  refine ⟨h.1,?_⟩
  intro J _ W g φ
  have e := weighted_recognition g h.1 φ h.2.1 h.2.2 (formal_criterion ch nul)
  exact ⟨e,fun G H => KY.kellerYang k G H e⟩

theorem divisor_forms (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k) :
    (∀ r : ℕ, 1 ≤ r → Recognized (odd k r)) ∧
    Recognized (plain k) ∧ Recognized (cubic k) :=
  ⟨fun _ h => weighted_recognized (odd_weighted k h) ch nul,
   weighted_recognized (plain_weighted k) ch nul,
   weighted_recognized (cubic_weighted k) ch nul⟩

#print axioms weighted_recognized
#print axioms divisor_forms
end HigherReconstruction.PCDual.GZ.Jacobi.Single
