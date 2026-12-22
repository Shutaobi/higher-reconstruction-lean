import HigherReconstruction.HRMarkedCFOriginalS2TrueFixedPhaseCoefficient31

/-! Sum original fixed-colour branches over the same literal
reattachment space used in the printed S2 factorization. The
actual child residual phase has no branch parameter; no choice,
sign or measure has been changed by the finite summation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open CFOriginalS2FaceInputs31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open scoped BigOperators Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1550000

theorem cfOriginalS2TrueFixedPhase_sum31 (P : Palette k I) (s : Axis b I → ℕ)
    (c : ↥G.arcs → Option I)
    (x : Inputs (CFOriginalS2InnerVertex31 F) k I) (y : Inputs (CFOriginalS2OuterVertex31 F) k I)
    (d : CFOriginalS2InnerVertex31 F → Angle.Pair) (e : CFOriginalS2OuterVertex31 F → Angle.Pair)
    (hx : ∀ v, Angle.Hom (x v) (d v)) (hy : ∀ v, Angle.Hom (y v) (e v)) :
    let cc := (cfOriginalS2ColourSplit31 F L h I) c
    let g := cfOriginalS2GroupedOrd31 F L h
    let d' := fun v => (cfOriginalS2MergedInput31 F L d e v).1
    let N : ℕ := if ∀ q r, cfOriginalS2ParentSiteCount31 c q r = s (q,r) then
      cfOriginalS2ParentOccurrences31 c else 0
    cfOriginalS2OutsideChoiceSum31 F L h (fun u =>
      cfActualArcFixedColourWeight31 P s d' (cfOriginalS2MergedInput31 F L x y)
        (cfOriginalS2RefilledColouredOrder31 F L h g u c)) =
      (N:k) • Weight.χ k (cfOriginalS2FactorResidualPhase31 F L h s cc.1 cc.2 d e) •
        cfOriginalS2OutsideChoiceSum31 F L h (fun u =>
          originalS2SignedRefillSummand31 P L h c x y d
            ((cfOriginalS2OutsideColourChoicesEquiv31 F L h cc.2).symm u)) := by
  dsimp only
  unfold cfOriginalS2OutsideChoiceSum31
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  exact cfOriginalS2TrueFixedPhaseCoefficient31 F L h P s c u x y d e hx hy

#print axioms cfOriginalS2TrueFixedPhase_sum31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
