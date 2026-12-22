import HigherReconstruction.DiagonalSection31CFOriginalARRTWGraftClosurePacket31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCodimPhaseLocal31

/-! Higher-order actual lower-form installer on a given labelled ARRTW
graft neighborhood. The same chart closure map supplies each literal
Codim arc at the *given* smoothness degree, so k=2 reaches the exact
local phase forms without a separate phase or radius-one assumption. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open FaceCensus

variable {b n : ℕ} {G : Codim b n}

theorem cf31ARRTWOriginalCodimPhaseFromGraft31 {k : WithTop ℕ∞}
    {C : Finset (Slot b n)} {N : Set (Chart ℝ b n)} {y₀ : Chart ℝ b n}
    {Z : CF31ARRTWOriginalTails31 b n}
    (F : CF31ARRTWOriginalShapeNeighborhood31 k N y₀ Z)
    (I : CF31ARRTWOriginalGraftIngress31 C N Z) :
    ∃ (L : CF31ARRTWOriginalGraftClosure31 F I) (Θ : ↥G.arcs → Chart ℝ b n → ℝ × ℝ),
      ∀ e, ContDiffOn ℝ k (Θ e) F.O ∧
        ∀ y : CF31ARRTWOriginalRelative31 C F.O,
          Θ e y.val = cf31ARRTWOriginalCodimPhase31 e (L.κ y).val ∧ radius (Θ e y.val) = 1 := by
  obtain ⟨L⟩ := cf31ARRTWOriginalGraftClosure_exists31 F I
  let E : Set (Chart ℝ b n) := F.O ∩ cf31A8CornerSector C
  let D : E → CF31ARRTWEllipsoidProduct31 b n := fun y => (L.κ y).val
  have R (y : E) (S : CF31ARRTWRetainedSubset31 b n) (i : ↥S.val) :
      cf31ARRTWOriginalTailShape31 Z S i y.val = (D y S).val i :=
    (L.shape_read y S i).symm
  obtain ⟨Θ,hΘ⟩ := cf31ARRTWOriginalCodimPhase_local31 (G:=G) F.O E D
    (cf31ARRTWOriginalTailShape31 Z) F.shape_smooth R
  exact ⟨L,Θ,hΘ⟩

#print axioms cf31ARRTWOriginalCodimPhaseFromGraft31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
