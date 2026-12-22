import HigherReconstruction.HRMarkedCFOriginalS2WeightedParentSum31

/-! The sum over the original literal outside choices equals the
actual selected two-factor composite before any measure is applied.
This isolates the shared exact signed vector for both sides of S2. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open CFOriginalS2FaceInputs31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open scoped BigOperators Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)

theorem cfOriginalS2RefilledFactorValue_sum31 (P : Palette k I) (c : ↥G.arcs → Option I)
    (x : Inputs (Fin F.aerials.card ⊕ Fin F.grounds.card) k I) (y : Inputs (Fin (b+1-F.aerials.card) ⊕ Fin (m-F.grounds.card+1)) k I)
    (d : (Fin F.aerials.card ⊕ Fin F.grounds.card) → Angle.Pair) (hx : ∀ v, Angle.Hom (x v) (d v)) :
    let S := originalInnerCF31 F L h
    let T := originalOuterCF31 F L h
    let cc := (cfOriginalS2ColourSplit31 F L h I) c
    let t := originalS2MarkVertex31 F L
    cfActualFactorValues31 P T cc.2 (Function.update y t (cfActualFactorValues31 P S cc.1 x)) =
      cfOriginalS2OutsideChoiceSum31 F L h (fun u =>
        originalS2SignedRefillSummand31 P L h c x y d
          ((cfOriginalS2OutsideColourChoicesEquiv31 F L h cc.2).symm u)) := by
  dsimp only
  have e := cfOriginalS2ActualCoeff_refill_signed31 F L h P c x y d hx
  dsimp only at e
  refine e.trans ?_
  exact cfOriginalS2OutsideColourChoices_sum31 F L h ((cfOriginalS2ColourSplit31 F L h I) c).2
    (originalS2SignedRefillSummand31 P L h c x y d)

#print axioms cfOriginalS2RefilledFactorValue_sum31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
