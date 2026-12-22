import HigherReconstruction.DiagonalAngularFaceOrientationWeight
import HigherReconstruction.DiagonalAngularFaceManySelection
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

namespace CFOrientation

/-- The two geometric signs are separate: the outward-first chart
factor is -1, and the choice of edge row enumeration adds sign π. -/
theorem real_rows (j : Fin n) {e : K} (he : e ≠ 0) (t y : K) (x : Fin n → K)
    (π : Equiv.Perm (Fin 1 ⊕ Fin n)) :
    ((realOrdered j e t * realOut).det / (realOrdered j e t).det) *
      (ManyGrounds.selected j (ManyGrounds.standard j ∘ π) 0 y x).det =
    -(Equiv.Perm.sign π : ℤ) * (cauchy y * ∏ i, cauchy (x i)) := by
  rw [real_outward_unit j he t,ManyGrounds.permuted_det]
  ring

theorem interior_rows (P : TwoAerial.All.Axis n → TwoAerial.All.Pick n)
    (π : Equiv.Perm (TwoAerial.All.Axis n)) (hp : TwoAerial.All.label ∘ P = π)
    {e : K} (he : e ≠ 0) (a c : K) (h : radius (a,c) = 1) (x : Chart K 0 n) :
    ((interiorOrdered (n:=n) e a c * realOut).det / (interiorOrdered (n:=n) e a c).det) *
      (TwoAerial.All.table P 0 a c (fun j => x (.inr j))).det =
    -(Equiv.Perm.sign π : ℤ) * ((graph n).rows x).det := by
  rw [interior_outward_unit he a c h,TwoAerial.All.permuted P π hp a c h x]
  ring

#print axioms real_rows
#print axioms interior_rows
end CFOrientation

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

