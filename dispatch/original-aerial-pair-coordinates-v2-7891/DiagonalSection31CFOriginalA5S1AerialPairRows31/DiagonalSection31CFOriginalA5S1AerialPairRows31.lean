import HigherReconstruction.DiagonalSection31CFOriginalA5S1AerialPairCoordinates31
import HigherReconstruction.DiagonalSection31CFOriginalOrbitHarmonicPhase31
import HigherReconstruction.DiagonalAngularFaceTwoAll

/-! Two-aerial S1 (CF A.5(b)) in the original chart with all outer labels
still present. External entries read the exact collapsed edge when it is
proper. The two opposing internal entries are regularized at positive
scale by the same already established two-point formulas: the actual
origin of their limiting rows is not evaluation on two coincident points. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31A5S1PairExternalPhase_zero31 (x : Chart ℝ b n) (u : ℝ × ℝ)
    (i : Fin (b+2)) (t : Vertex (b+1) n) :
    cf31HarmonicPairPhase (aerial (cf31A5S1PairChart x 0 u) i)
      (point (cf31A5S1PairChart x 0 u) t) =
    cf31HarmonicPairPhase (aerial x (cf31A5S1PairMerge b i))
      (point x (cf31A5S1PairMergeVertex b n t)) := by
  rw [cf31A5S1PairAerial_zero31, cf31A5S1PairPoint_zero31]

theorem cf31A5S1PairExternalRow_zero31 (x v : Chart ℝ b n) (u w : ℝ × ℝ)
    (i : Fin (b+2)) (t : Vertex (b+1) n) :
    printedCFAngleForm31 (cf31A5S1PairChart x 0 u) (cf31A5S1PairVelocity v 0 w) i t =
      printedCFAngleForm31 x v (cf31A5S1PairMerge b i)
        (cf31A5S1PairMergeVertex b n t) := by
  unfold printedCFAngleForm31
  rw [cf31A5S1PairAerial_zero31, cf31A5S1PairPoint_zero31, cf31A5S1PairSpeed_zero31,
    cf31A5S1PairTangent_zero31]

theorem cf31A5S1PairInternalRows_away31 (x v : Chart ℝ b n) (u w : ℝ × ℝ)
    {ρ : ℝ} (hρ : ρ ≠ 0) :
    printedCFAngleForm31 (cf31A5S1PairChart x ρ u) (cf31A5S1PairVelocity v ρ w)
        0 (.inl (cf31A5S1PairMoving b)) = TwoAerial.internal ρ u.1 u.2 w.1 w.2 ∧
    printedCFAngleForm31 (cf31A5S1PairChart x ρ u) (cf31A5S1PairVelocity v ρ w)
        (cf31A5S1PairMoving b) (.inl 0) = TwoAerial.All.reverse ρ u.1 u.2 w.1 w.2 := by
  let q : Fin n → ℝ := fun j => x (.inr j)
  let dq : Fin n → ℝ := fun j => v (.inr j)
  let X := TwoAerial.chart ρ u.1 u.2 q
  let V := TwoAerial.velocity ρ w.1 w.2 dq
  refine ⟨?_, ?_⟩
  · calc
      _ = printedCFAngleForm31 X V 0 (.inl 1) := rfl
      _ = form X V 0 (.inl 1) := printedCFAngleForm_eq31 _ _ _ _
      _ = _ := TwoAerial.internal_away hρ u.1 u.2 w.1 w.2 q dq
  · calc
      _ = printedCFAngleForm31 X V 1 (.inl 0) := rfl
      _ = form X V 1 (.inl 0) := printedCFAngleForm_eq31 _ _ _ _
      _ = _ := TwoAerial.All.reverse_away hρ u.1 u.2 w.1 w.2 q dq

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5S1PairExternalPhase_zero31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5S1PairExternalRow_zero31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5S1PairInternalRows_away31
