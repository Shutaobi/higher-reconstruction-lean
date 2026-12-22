import HigherReconstruction.DiagonalSection31CFOriginalARRTWPairPointRead31
import HigherReconstruction.DiagonalSection31CFOriginalA5S1MagnifiedGapResidual31
import HigherReconstruction.DiagonalSection31CFOriginalDoubledHarmonicProjection31

/-! One actual S₁ ordered collapse: the distinguished aerial source
and the moving aerial target. Only the direct raw gap contains ρ; the
reflected source remains at nonzero distance from the target. The two
labels are those of the original doubled configuration. The explicit extensions of their ellipsoid evaluations are compared on the
given collar parameter space, not on an undisplayed compact atlas. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWS1DirectPair31 (b n : ℕ) : CFDoubleOpenPair31 (b+1) n :=
  ⟨(.inl 0,.inl (cf31A5S1PairMoving b)), by
    intro e
    have e' : (0 : Fin (b+2)) = cf31A5S1PairMoving b := Sum.inl.inj e
    have h := congrArg Fin.val e'
    change (0:ℕ) = 1 at h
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

def cf31ARRTWS1FactorPoint31 (reflected second : Bool)
    (z : CFAerialPairCollarParameters31 b n) : ℝ × ℝ :=
  cf31ARRTWPairPointOfDirection31 second (cf31UnitPhase
    (if reflected then cf31A5S1ReflectedResidual31 z else cf31A5S1DirectResidual31 z))

theorem cf31ARRTWS1FactorPoint_open31 (reflected second : Bool)
    (z : CFAerialPairCollarParameters31 b n) (U : CFConfPlus31 ℝ (b+1) n)
    (hρ : 0 < z.2.1)
    (h₀ : U.air 0 = aerial (cf31A5S1PairChart z.1 z.2.1 z.2.2) 0)
    (h₁ : U.air (cf31A5S1PairMoving b) =
      aerial (cf31A5S1PairChart z.1 z.2.1 z.2.2) (cf31A5S1PairMoving b))
    (hd : 0 < radius (cf31A5S1DirectResidual31 z))
    (hr : 0 < radius (cf31A5S1ReflectedResidual31 z)) :
    let p := if reflected then cf31ARRTWS1ReflectedPair31 b n else cf31ARRTWS1DirectPair31 b n
    let w := cf31ARRTWOpenEllipsoid31 U (cf31ARRTWPairSubset31 p)
    cf31ARRTWS1FactorPoint31 reflected second z =
      if second then w.val (cf31ARRTWPairSecond31 p) else w.val (cf31ARRTWPairFirst31 p) := by
  have gaps := cf31A5S1Pair_aerialGaps31 z
  cases reflected
  · have e : cf31DoubleOpenGap U (cf31ARRTWS1DirectPair31 b n) =
        z.2.1 • cf31A5S1DirectResidual31 z := by
      change U.air 0 - U.air (cf31A5S1PairMoving b) = _
      rw [h₀,h₁]
      exact gaps.1
    have ed := cf31ARRTWPairPointOfDirection_open31 U (cf31ARRTWS1DirectPair31 b n) second
    rw [e, cf31UnitPhase_pos_smul z.2.1 hρ _ hd] at ed
    exact ed
  · have e : cf31DoubleOpenGap U (cf31ARRTWS1ReflectedPair31 b n) =
        (1:ℝ) • cf31A5S1ReflectedResidual31 z := by
      change bar (U.air 0) - U.air (cf31A5S1PairMoving b) = _
      rw [h₀,h₁]
      exact gaps.2
    have er := cf31ARRTWPairPointOfDirection_open31 U (cf31ARRTWS1ReflectedPair31 b n) second
    rw [e, cf31UnitPhase_pos_smul 1 zero_lt_one _ hr] at er
    exact er

#print axioms cf31ARRTWS1_actualPairs31
#print axioms cf31ARRTWS1FactorPoint_open31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
