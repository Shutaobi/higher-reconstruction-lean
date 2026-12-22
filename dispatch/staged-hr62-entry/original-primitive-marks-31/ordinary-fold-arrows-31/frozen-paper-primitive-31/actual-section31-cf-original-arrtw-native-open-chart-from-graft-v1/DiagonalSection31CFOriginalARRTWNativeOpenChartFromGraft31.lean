import HigherReconstruction.DiagonalSection31CFOriginalARRTWNativeOpenGraftChart31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedShapeRegularity31

/-! The native strict chart f used by the original A.8 atlas is
constructed from the literal published reinsertion expression.
On the same strict sector it reads the same normalized original
configuration, and its differentiability uses only positivity of
the first labelled upper point there. -/
noncomputable section
open scoped Topology
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWNativeOpenChart_of_graft31 {k : WithTop ℕ∞}
    (C : Finset (Slot b n)) (N : Set (Chart ℝ b n)) (hN : IsOpen N)
    (L : CFDoubleLabels31 b n → List ((Chart ℝ b n → ℝ × ℝ) × (Chart ℝ b n → ℝ)))
    (hL : ∀ j a, a ∈ L j → ContDiffOn ℝ k a.1 N ∧ ContDiffOn ℝ k a.2 N)
    (raw : (N ∩ cf31A8CornerStrict C : Set (Chart ℝ b n)) →
      CF31ARRTWOriginalOpenDouble31 b n)
    (hread : ∀ y j, (raw y).val j =
      cf31GraftPath ((L j).map (fun a => (a.1 y.val,a.2 y.val))) 0) :
    ∃ f : Chart ℝ b n → Chart ℝ b n,
      (∀ y : (N ∩ cf31A8CornerStrict C : Set (Chart ℝ b n)),
        f y.val = (cfNormalizeAffine31 (cf31ARRTWOriginalOpenDouble_toConfig31 (raw y))).val) ∧
      ∀ y ∈ N ∩ cf31A8CornerStrict C, ContDiffAt ℝ k f y := by
  let z (y : Chart ℝ b n) (j : CFDoubleLabels31 b n) : ℝ × ℝ :=
    cf31GraftPath ((L j).map (fun a => (a.1 y,a.2 y))) 0
  let f (y : Chart ℝ b n) : Chart ℝ b n := cf31ARRTWDoubleToNativeChart31 (z y)
  have e (y : (N ∩ cf31A8CornerStrict C : Set (Chart ℝ b n))) : (raw y).val = z y.val :=
    funext (hread y)
  refine ⟨f,?_,?_⟩
  · intro y
    change cf31ARRTWDoubleToNativeChart31 (z y.val) = _
    rw [← e y]
    exact cf31ARRTWDoubleToNativeChart_read31 (raw y)
  · intro y hy
    let v : (N ∩ cf31A8CornerStrict C : Set (Chart ℝ b n)) := ⟨y,hy⟩
    have hpos : 0 < (z y (.inl 0)).2 := by
      rw [show z y = (raw v).val from (e v).symm]
      exact (raw v).property.2.1 0
    have hx (j : CFDoubleLabels31 b n) : ContDiffAt ℝ k (fun x => z x j) y :=
      (cf31GraftPath_contDiffOnOrder31 (L j) (hL j)).contDiffAt (hN.mem_nhds hy.1)
    exact cf31ARRTWDoubleToNativeChart_contDiffAt31 z y hx hpos

#print axioms cf31ARRTWNativeOpenChart_of_graft31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
