import HigherReconstruction.HRMarkedCFActualArcIncomingAppend31
import HigherReconstruction.HRMarkedCFActualFactorTargetDegree31

/-! Each actual parent coefficient carries precisely the original
Laurent bidegree, shifted by the literal ordered incoming word. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {b m : ℕ}

def cfActualArcOutputBidegree31 (l : List (CFActualColouredArc31 b m I))
    (d : Vertex b m → Angle.Pair) (v : Vertex b m) : Angle.Pair :=
  d v + ((cfActualArcIncomingColours31 l v).map (fun r => (flag r).shift)).sum

theorem cfActualArcIncomingAt_hom31 (P : Palette k I) (l : List (CFActualColouredArc31 b m I))
    (x : Inputs (Vertex b m) k I) (d : Vertex b m → Angle.Pair)
    (hx : ∀ v, Angle.Hom (x v) (d v)) (v : Vertex b m) :
    Angle.Hom (cfActualArcIncomingAt31 P l x v) (cfActualArcOutputBidegree31 l d v) :=
  cfActualIncoming_hom31 P (cfActualArcIncomingColours31 l v) (hx v)

#print axioms cfActualArcIncomingAt_hom31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
