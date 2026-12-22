import HigherReconstruction.HRMarkedCFOriginalS2WeightedParentSum31
import HigherReconstruction.HRMarkedCFOriginalS2ParentExpandedProduct31

/-! Read the actual existing signed outside-choice summand in the
same vertex blocks used by the genuine parent word. This only
extracts the original dynamic refill sign; it is not a sign agreement
with the parent tau. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.OrderingSign CFOriginalS2FaceInputs31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)

def cfOriginalS2RefillExponent31
    (ci : CFOriginalS2InnerAxis31 F L h → Option I) (co : CFOriginalS2OutsideAxis31 F L h → Option I)
    (u : CFOriginalS2RefillSelection31 F L h) (d : CFOriginalS2InnerVertex31 F → Angle.Pair) : ℤ :=
  let e := (finSumFinEquiv (m:=F.aerials.card) (n:=F.grounds.card)).symm
  let rs := cfOriginalS2OutsideMarkColours31 F L h co
  let p := (cfOriginalS2OutsideColourChoicesEquiv31 F L h co).symm u
  cfActualRefillPathExponent31 rs p
    (cfActualFactorTargetDegree31 (cfActualInnerFactor31 F L h).factor ci d ∘ e)

theorem cfOriginalS2SignedRefillSummand_read31 (P : Palette k I)
    (c : ↥G.arcs → Option I) (u : CFOriginalS2RefillSelection31 F L h)
    (x : Inputs (CFOriginalS2InnerVertex31 F) k I) (y : Inputs (CFOriginalS2OuterVertex31 F) k I)
    (d : CFOriginalS2InnerVertex31 F → Angle.Pair) :
    let cc := (cfOriginalS2ColourSplit31 F L h I) c
    originalS2SignedRefillSummand31 P L h c x y d
      ((cfOriginalS2OutsideColourChoicesEquiv31 F L h cc.2).symm u) =
        koszulSign k (cfOriginalS2RefillExponent31 F L h cc.1 cc.2 u d) •
          ((cfActualFactorVertices31 (b+1-F.aerials.card) (m-F.grounds.card+1)).map
            (cfOriginalS2UnsignedBranchAt31 F L h P cc.1 cc.2 u x y)).prod := by
  rfl

#print axioms cfOriginalS2SignedRefillSummand_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
