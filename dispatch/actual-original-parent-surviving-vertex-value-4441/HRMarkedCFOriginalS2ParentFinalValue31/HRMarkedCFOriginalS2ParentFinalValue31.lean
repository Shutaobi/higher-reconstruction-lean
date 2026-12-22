import HigherReconstruction.HRMarkedCFOriginalS2MergedInput31
import HigherReconstruction.HRMarkedCFOriginalS2FactorIncomingWords31

/-! The same reattached parent has the actual inside word followed by
the actual refilled outside word. The vertex values are the literal
incoming actions, and at an original survivor the entire inside
word does nothing. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)

def cfOriginalS2ParentFinalValue31 (P : Palette k I)
    (ci : CFOriginalS2InnerAxis31 F L h → Option I)
    (co : CFOriginalS2OutsideAxis31 F L h → Option I)
    (u : CFOriginalS2RefillSelection31 F L h)
    (x : Inputs (CFOriginalS2InnerVertex31 F) k I)
    (y : Inputs (CFOriginalS2OuterVertex31 F) k I) (v : Vertex b m) : Exterior k I :=
  cfActualArcIncomingAt31 P
    (cfOriginalS2InnerParentColouredWord31 F L h ci ++ cfOriginalS2OuterParentColouredWord31 F L h u co)
    (cfOriginalS2MergedInput31 F L x y) v

theorem cfOriginalS2ParentFinal_survivor31 (P : Palette k I)
    (ci : CFOriginalS2InnerAxis31 F L h → Option I)
    (co : CFOriginalS2OutsideAxis31 F L h → Option I)
    (u : CFOriginalS2RefillSelection31 F L h)
    (x : Inputs (CFOriginalS2InnerVertex31 F) k I)
    (y : Inputs (CFOriginalS2OuterVertex31 F) k I) (v : CFOriginalS2OutsideVertex31 F) :
    cfOriginalS2ParentFinalValue31 F L h P ci co u x y v.val =
      cfActualFactorTargetRead31 P (cfActualOutsideFactor31 F L h).factor co y
        ((cfOriginalS2OuterVertexEquiv31 F L).symm (some v)) := by
  rw [cfOriginalS2ParentFinalValue31,cfActualArcIncomingAt_append31]
  simp only [cfActualArcIncomingAt31,cfOriginalS2MergedInput_survivor31,
    cfOriginalS2InnerIncoming_outside31,cfOriginalS2OuterIncoming_survivor31,List.map_nil]
  rfl

#print axioms cfOriginalS2ParentFinal_survivor31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
