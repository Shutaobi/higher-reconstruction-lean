import HigherReconstruction.DiagonalAngularFaceCensus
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

namespace FaceCensus
/- CF A.5 writes the displacement from the target to the source.
Angle.form writes the opposite displacement. Since both the vector
and its tangent change sign, these are the SAME differential form. -/
theorem source_angle (x h : Chart K b m) (a : Motion.Stokes.Configuration.Arc b m) :
    form x h a.1 a.2 =
      dArg (aerial x a.1 - point x a.2) (speed h a.1 - tangent h a.2) -
      dArg (bar (aerial x a.1) - point x a.2) (bar (speed h a.1) - tangent h a.2) := by
  have reverse (p q v w : K × K) : dArg (p-q) (v-w) = dArg (q-p) (w-v) := by
    have e := InteriorFace.common_scale (p-q) (v-w) (t:=(-1:K)) (neg_ne_zero.mpr one_ne_zero)
    have h₁ : ((-1:K)*(p-q).1,(-1:K)*(p-q).2) = q-p := by
      ext <;> simp
    have h₂ : ((-1:K)*(v-w).1,(-1:K)*(v-w).2) = w-v := by
      ext <;> simp
    rw [h₁,h₂] at e
    exact e.symm
  unfold form
  rw [reverse (point x a.2),reverse (point x a.2)]

#print axioms source_angle
end FaceCensus

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

