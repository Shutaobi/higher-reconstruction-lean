import HigherReconstruction.HRMarkedCFOriginalS2FactorResidualPhase31

/-! The same actual grouped original τ branch is its original source
occurrence factor (or zero), the fixed phase of genuine inner/outer
operators, and the exact same signed refill value. The phase is now
proved independent of the choice of marked reattachment. This is
not yet the independent analytic boundary/orientation assertion. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open CFOriginalS2FaceInputs31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1900000

theorem cfOriginalS2TrueFixedPhaseCoefficient31 (P : Palette k I) (s : Axis b I → ℕ)
    (c : ↥G.arcs → Option I) (u : CFOriginalS2RefillSelection31 F L h)
    (x : Inputs (CFOriginalS2InnerVertex31 F) k I) (y : Inputs (CFOriginalS2OuterVertex31 F) k I)
    (d : CFOriginalS2InnerVertex31 F → Angle.Pair) (e : CFOriginalS2OuterVertex31 F → Angle.Pair)
    (hx : ∀ v, Angle.Hom (x v) (d v)) (hy : ∀ v, Angle.Hom (y v) (e v)) :
    let cc := (cfOriginalS2ColourSplit31 F L h I) c
    let g := cfOriginalS2GroupedOrd31 F L h
    let d' := fun v => (cfOriginalS2MergedInput31 F L d e v).1
    let N : ℕ := if ∀ q r, cfOriginalS2ParentSiteCount31 c q r = s (q,r) then
      cfOriginalS2ParentOccurrences31 c else 0
    cfActualArcFixedColourWeight31 P s d' (cfOriginalS2MergedInput31 F L x y)
      (cfOriginalS2RefilledColouredOrder31 F L h g u c) =
        (N:k) • Weight.χ k (cfOriginalS2FactorResidualPhase31 F L h s cc.1 cc.2 d e) •
          originalS2SignedRefillSummand31 P L h c x y d
            ((cfOriginalS2OutsideColourChoicesEquiv31 F L h cc.2).symm u) := by
  dsimp only
  let g := cfOriginalS2GroupedOrd31 F L h
  let cc := (cfOriginalS2ColourSplit31 F L h I) c
  let N : ℕ := if ∀ q r, cfOriginalS2ParentSiteCount31 c q r = s (q,r) then
    cfOriginalS2ParentOccurrences31 c else 0
  let w := cfOriginalS2InnerParentColouredWord31 F L h cc.1 ++ cfOriginalS2OuterParentColouredWord31 F L h u cc.2
  have hword : cfOriginalS2RefilledColouredOrder31 F L h g u c = w :=
    cfOriginalS2GroupedWord_actual31 F L h u c
  have hN : consume s (cfActualArcSites31 (cfOriginalS2RefilledColouredOrder31 F L h g u c))=N :=
    cfOriginalS2RefilledConsume31 F L h g u c s
  rw [hword] at hN
  let E := cfOriginalS2ParentRelativePhase31 F L h s cc.1 cc.2 u d e
  let K := cfOriginalS2FactorResidualPhase31 F L h s cc.1 cc.2 d e
  have H := cfOriginalS2ParentRelativePhase_read31 F L h P s c u x y d e hx hy
  dsimp only at H
  rw [H]
  change (N:k) • Weight.χ k E • _ = (N:k) • Weight.χ k K • _
  by_cases h0 : N=0
  · simp only [h0,Nat.cast_zero,zero_smul]
  · have hl : consume s (cfActualArcSites31 w) ≠ 0 := fun e => h0 (hN.symm.trans e)
    obtain ⟨j,hj⟩ := cfOriginalS2FactorResidualPhase_read31 F L h s cc.1 cc.2 u d e hl
    have hK : Weight.χ k E = Weight.χ k K := by
      apply Weight.sign_congr
      change (cfOriginalS2ParentRelativePhase31 F L h s cc.1 cc.2 u d e)%2 =
        (cfOriginalS2FactorResidualPhase31 F L h s cc.1 cc.2 d e)%2
      omega
    rw [hK]

#print axioms cfOriginalS2TrueFixedPhaseCoefficient31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
