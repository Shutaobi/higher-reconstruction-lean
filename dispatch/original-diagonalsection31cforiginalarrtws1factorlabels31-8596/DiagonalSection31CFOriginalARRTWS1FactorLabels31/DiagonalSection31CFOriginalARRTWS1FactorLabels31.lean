import HigherReconstruction.DiagonalSection31CFOriginalDoubledHarmonicProjection31
import HigherReconstruction.DiagonalSection31CFOriginalA5S1AerialPairCoordinates31

/-! The frozen S₁ edge 0 to the moving aerial label. Its reflected
direction keeps the same upper target; the two lower leaves are not
substituted for that harmonic factor. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWS1DirectPair31 (b n : ℕ) : CFDoubleOpenPair31 (b+1) n :=
  ⟨(.inl 0,.inl (cf31A5S1PairMoving b)), by
    intro e
    have e' : (0 : Fin (b+2)) = cf31A5S1PairMoving b := Sum.inl.inj e
    have h : (0:ℕ) = 1 := congrArg (fun i : Fin (b+2) => i.val) e'
    exact Nat.zero_ne_one h⟩

def cf31ARRTWS1ReflectedPair31 (b n : ℕ) : CFDoubleOpenPair31 (b+1) n :=
  ⟨(.inr (.inl 0),.inl (cf31A5S1PairMoving b)), by
    intro e
    cases e⟩

theorem cf31ARRTWS1_actualPairs31 (G : Graph (b+1) n) (e : Slot (b+1) n)
    (hs : G.src e = 0) (ht : G.dst e = Sum.inl (cf31A5S1PairMoving b)) :
    cf31DoublePhaseDirectPair G e = cf31ARRTWS1DirectPair31 b n ∧
      cf31DoublePhaseReflectedPair G e = cf31ARRTWS1ReflectedPair31 b n := by
  have h : cf31DoublePhaseTargetLabel G e = Sum.inl (cf31A5S1PairMoving b) := by
    unfold cf31DoublePhaseTargetLabel
    rw [ht]
  constructor
  · apply Subtype.ext
    change (.inl (G.src e),cf31DoublePhaseTargetLabel G e) =
      ((.inl 0,.inl (cf31A5S1PairMoving b)) :
        CFDoubleLabels31 (b+1) n × CFDoubleLabels31 (b+1) n)
    rw [hs,h]
  · apply Subtype.ext
    change (.inr (.inl (G.src e)),cf31DoublePhaseTargetLabel G e) =
      ((.inr (.inl 0),.inl (cf31A5S1PairMoving b)) :
        CFDoubleLabels31 (b+1) n × CFDoubleLabels31 (b+1) n)
    rw [hs,h]

#print axioms cf31ARRTWS1_actualPairs31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
