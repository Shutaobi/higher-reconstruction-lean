import HigherReconstruction.GWVelocity
import HigherReconstruction.GWCyclic

/-!
# Exactly the algebraic Moser input and output in word-length coordinates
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

open HigherReconstruction.Moser.InverseLimit (WordSeries JetTower)

/-- Interface to the equal-ideal Moser theorem. This is a hypothesis below, not its proof. -/
def JetCriterion (k J : Type u) [Field k] : Prop :=
  ∀ W V : WordSeries k J,
    W.val 0 = 0 → W.val 1 = 0 → V.val 0 = 0 → V.val 1 = 0 →
    jac (order J) W.val = jac (order J) V.val →
    PiNI (order J) (jac (order J) W.val) (V.val-W.val) →
    ∃ A : JetTower k J (fun _ : J => 1),
      ArrowApprox (fun _ : J => 1) (allComms k (fun _ : J => 1))
        ((A.toEquiv W).val - V.val)

variable [Fintype J] [CharZero k]

theorem jet_ready (hw : ∀ i, 0 < w i) {x y : Free k J}
    (hx : Van 2 x) (hy : Van 2 y)
    (e : jac (order J) (asFormal x).val = jac (order J) (asFormal y).val)
    (h : Homogeneous w (jac (order J) (asFormal x).val)) :
    (toWord x).val 0 = 0 ∧ (toWord x).val 1 = 0 ∧
    (toWord y).val 0 = 0 ∧ (toWord y).val 1 = 0 ∧
    jac (order J) (toWord x).val = jac (order J) (toWord y).val ∧
    PiNI (order J) (jac (order J) (toWord x).val) ((toWord y).val-(toWord x).val) :=
  ⟨vanish_piece x hx 0 (by decide),vanish_piece x hx 1 (by decide),
   vanish_piece y hy 0 (by decide),vanish_piece y hy 1 (by decide),e,
   weighted_delta hw (hx.mono (by decide)) (hy.mono (by decide)) e h⟩

theorem tower_of_homogeneous (criterion : JetCriterion k J)
    (hw : ∀ i, 0 < w i) {x y : Free k J} (hx : Van 2 x) (hy : Van 2 y)
    (e : jac (order J) (asFormal x).val = jac (order J) (asFormal y).val)
    (h : Homogeneous w (jac (order J) (asFormal x).val)) : JetWitness x y := by
  obtain ⟨h₀,h₁,g₀,g₁,he,hv⟩ := jet_ready hw hx hy e h
  exact criterion (toWord x) (toWord y) h₀ h₁ g₀ g₁ he hv

#print axioms jet_ready
#print axioms tower_of_homogeneous
end Weights
end HigherReconstruction.PCDual.GZ.Jacobi
