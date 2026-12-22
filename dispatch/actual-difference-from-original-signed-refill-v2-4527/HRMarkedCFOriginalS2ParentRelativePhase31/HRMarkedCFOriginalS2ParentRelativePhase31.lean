import HigherReconstruction.HRMarkedCFOriginalS2RefillSummandRead31
import HigherReconstruction.HRMarkedCFOriginalS2ParentVertexSign31
import HigherReconstruction.HRMarkedCFActualArcFixedColourSwap31
import HigherReconstruction.HRMarkedCFOriginalS2GroupedWordRead31
import HigherReconstruction.HRMarkedCFOriginalS2RefilledConsume31

/-! The actual parent tau coefficient and the same signed refill
summand differ by one explicitly computed residual phase: true
source/target operator crossing plus vertex shuffle, minus the
already verified derivative-distribution sign. The measured
boundary needs the independent comparison of this residue with the
original factor phases. No cancellation is assumed here. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open CFOriginalS2FaceInputs31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1800000

def cfOriginalS2ParentRelativePhase31 (s : Axis b I → ℕ)
    (ci : CFOriginalS2InnerAxis31 F L h → Option I) (co : CFOriginalS2OutsideAxis31 F L h → Option I)
    (u : CFOriginalS2RefillSelection31 F L h)
    (d : CFOriginalS2InnerVertex31 F → Angle.Pair) (e : CFOriginalS2OuterVertex31 F → Angle.Pair) : ℤ :=
  let w := cfOriginalS2InnerParentColouredWord31 F L h ci ++ cfOriginalS2OuterParentColouredWord31 F L h u co
  let d' := fun v => (cfOriginalS2MergedInput31 F L d e v).1
  cfActualArcWordExponent31 s d' w + cfOriginalS2ParentVertexExponent31 F L h ci co u d e -
    cfOriginalS2RefillExponent31 F L h ci co u d

omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem cfOriginalS2Phase_split31 (A B C : ℤ) :
    Weight.χ k A * koszulSign k B = Weight.χ k (A+B-C) * koszulSign k C := by
  change Weight.χ k A * Weight.χ k B =
    Weight.χ k (A+B-C) * Weight.χ k C
  rw [← Weight.sign_sum,← Weight.sign_sum]
  congr 1
  ring

theorem cfOriginalS2ParentRelativePhase_read31 (P : Palette k I) (s : Axis b I → ℕ)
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
        (N:k) • Weight.χ k (cfOriginalS2ParentRelativePhase31 F L h s cc.1 cc.2 u d e) •
          originalS2SignedRefillSummand31 P L h c x y d
            ((cfOriginalS2OutsideColourChoicesEquiv31 F L h cc.2).symm u) := by
  dsimp only
  let g := cfOriginalS2GroupedOrd31 F L h
  let cc := (cfOriginalS2ColourSplit31 F L h I) c
  let d' := fun v => (cfOriginalS2MergedInput31 F L d e v).1
  let w := cfOriginalS2InnerParentColouredWord31 F L h cc.1 ++ cfOriginalS2OuterParentColouredWord31 F L h u cc.2
  let N : ℕ := if ∀ q r, cfOriginalS2ParentSiteCount31 c q r = s (q,r) then
    cfOriginalS2ParentOccurrences31 c else 0
  have hw : cfOriginalS2RefilledColouredOrder31 F L h g u c = w :=
    cfOriginalS2GroupedWord_actual31 F L h u c
  have hn : consume s (cfActualArcSites31 (cfOriginalS2RefilledColouredOrder31 F L h g u c)) = N :=
    cfOriginalS2RefilledConsume31 F L h g u c s
  rw [hw] at hn
  have hv := cfOriginalS2ParentOrderedValue_signed31 F L h P cc.1 cc.2 u x y d e hx hy
  have hr := cfOriginalS2SignedRefillSummand_read31 F L h P c u x y d
  dsimp only at hv hr
  rw [hw,cfActualArcFixedColourWeight31,hn,hv,hr,cfOriginalS2ParentRelativePhase31]
  simp only [smul_smul,mul_assoc]
  rw [cfOriginalS2Phase_split31]

#print axioms cfOriginalS2Phase_split31
#print axioms cfOriginalS2ParentRelativePhase_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
