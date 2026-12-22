import HigherReconstruction.DiagonalAngularFaceSingletonJoin
import HigherReconstruction.DiagonalAngularFaceParametricSelected
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

namespace Analytic
variable [LinearOrder K] {h : Type} [Field h]
variable (A : Analytic K k) (f : k →+* h)

/-- Same analytic integrals over the same real chart, followed by the
coefficient inclusion. This is not an integral over h and constructs
no analytic weights on arbitrary fields. -/
def changeScalar : Analytic K h where
  positive := A.positive
  τ := A.τ
  nonzero := A.nonzero
  scalar := f.comp A.scalar
  chart := A.chart
  zero := A.zero
  negative := A.negative
  axis := A.axis
  one_axis := A.one_axis
  whole := A.whole
  fubini := A.fubini
  diagonal_null := A.diagonal_null
  sum_integral := A.sum_integral
  symmetry := A.symmetry
  restriction := A.restriction

omit [CharZero k] in
theorem change_weight {b m : ℕ} (G : Graph b m) :
    ((A.changeScalar f).volumes b m).weight G = f ((A.volumes b m).weight G) := rfl

omit [CharZero k] in
theorem change_face {b m : ℕ} {G : FaceCensus.Codim b m}
    {S : ParametricFace.RealFace G} (V : S.Local (K:=K)) :
    V.value (A.changeScalar f) = f (V.value A) := rfl

#print axioms change_weight
#print axioms change_face
end Analytic

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

