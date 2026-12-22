import HigherReconstruction.HRMarkedCFActualArcOutputBidegree31
import HigherReconstruction.HRMarkedCFOriginalS2MergedInputHom31
import HigherReconstruction.HRMarkedCFOriginalS2ParentExpandedProduct31
import HigherReconstruction.HRMarkedCFActualVertexProductReorder31

/-! The actual parent ordered target product differs from the
unsigned true factor composition by precisely the homogeneous vertex
shuffle. This is the same literal parent after reattachment, with no
condition on an unproved analytic pullback. Source/operator and
edge-order phases are separate. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1600000

def cfOriginalS2ParentVertexExponent31
    (ci : CFOriginalS2InnerAxis31 F L h → Option I) (co : CFOriginalS2OutsideAxis31 F L h → Option I)
    (u : CFOriginalS2RefillSelection31 F L h)
    (d : CFOriginalS2InnerVertex31 F → Angle.Pair) (e : CFOriginalS2OuterVertex31 F → Angle.Pair) : ℤ :=
  let w := cfOriginalS2InnerParentColouredWord31 F L h ci ++ cfOriginalS2OuterParentColouredWord31 F L h u co
  let dv := cfActualArcOutputBidegree31 w (cfOriginalS2MergedInput31 F L d e)
  let p := fun v => (dv v).1
  cfActualVertexInv31 p (vertices b m) - cfActualVertexInv31 p (cfOriginalS2ExpandedVertexOrder31 F L)

theorem cfOriginalS2ParentOrderedValue_signed31 (P : Palette k I)
    (ci : CFOriginalS2InnerAxis31 F L h → Option I) (co : CFOriginalS2OutsideAxis31 F L h → Option I)
    (u : CFOriginalS2RefillSelection31 F L h)
    (x : Inputs (CFOriginalS2InnerVertex31 F) k I) (y : Inputs (CFOriginalS2OuterVertex31 F) k I)
    (d : CFOriginalS2InnerVertex31 F → Angle.Pair) (e : CFOriginalS2OuterVertex31 F → Angle.Pair)
    (hx : ∀ v, Angle.Hom (x v) (d v)) (hy : ∀ v, Angle.Hom (y v) (e v)) :
    let w := cfOriginalS2InnerParentColouredWord31 F L h ci ++ cfOriginalS2OuterParentColouredWord31 F L h u co
    cfActualArcOrderedValue31 P (cfOriginalS2MergedInput31 F L x y) w =
      koszulSign k (cfOriginalS2ParentVertexExponent31 F L h ci co u d e) •
      ((cfActualFactorVertices31 (b+1-F.aerials.card) (m-F.grounds.card+1)).map
        (cfOriginalS2UnsignedBranchAt31 F L h P ci co u x y)).prod := by
  dsimp only
  let w := cfOriginalS2InnerParentColouredWord31 F L h ci ++ cfOriginalS2OuterParentColouredWord31 F L h u co
  let x' := cfOriginalS2MergedInput31 F L x y
  let d' := cfOriginalS2MergedInput31 F L d e
  let dv := fun v => (cfActualArcOutputBidegree31 w d' v).1
  let z := cfOriginalS2ParentFinalValue31 F L h P ci co u x y
  have hz (v : Vertex b m) : z v ∈ piece k I (dv v) :=
    (cfActualArcIncomingAt_hom31 P w x' d'
      (cfOriginalS2MergedInput_hom31 F L x y d e hx hy) v).int
  rw [cfActualArcOrderedValue_read31]
  have hp := cfActualVertexProducts_perm31 P dv z hz (cfOriginalS2ExpandedVertexOrder_perm31 F L).symm
  change ((vertices b m).map z).prod = _
  rw [hp,cfOriginalS2ParentExpandedProduct31]
  rfl

#print axioms cfOriginalS2ParentOrderedValue_signed31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
