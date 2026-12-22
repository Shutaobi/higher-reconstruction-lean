import HigherReconstruction.DiagonalAngularFaceOrientation
import HigherReconstruction.DiagonalAngularFaceManyIntegral
import HigherReconstruction.DiagonalAngularFaceTwoAll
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
variable [LinearOrder K] (A : Analytic K k)

omit [CharZero k] in
theorem real_weight (j : Fin n) (e y : K) (he : e ≠ 0)
    (J : (K × OpenChart K 0 n → K) → K) (face : K)
    (restrict : face = ((realOrdered j e y * realOut).det / (realOrdered j e y).det) *
      J (fun z => (ManyGrounds.selected j (ManyGrounds.standard j) 0 z.1
        (fun i => z.2.val (.inr i))).det))
    (fubini : J (fun z => cauchy z.1 * ((graph n).rows z.2.val).det) =
      A.axis cauchy * A.chart 0 n (fun x => ((graph n).rows x.val).det)) :
    A.scalar (face / A.τ ^ (Fintype.card (Slot 1 n)-1)) =
      -((A.volumes 0 1).weight (graph 1) * (A.volumes 0 n).weight (graph n)) := by
  rw [real_outward_unit j he y] at restrict
  let D : ManyGrounds.FaceIntegral A j := ⟨J,face,-1,restrict,fubini⟩
  have d := ManyGrounds.normalized A j D
  change A.scalar (face / _) = A.scalar (-1) * _ * _ at d
  simpa using d

omit [CharZero k] in
theorem interior_weight (e a c : K) (he : e ≠ 0) (hc : radius (a,c) = 1)
    (I : (TwoAerial.Circle K → K) → K)
    (J : (TwoAerial.Circle K × OpenChart K 0 n → K) → K) (face : K)
    (restrict : face = ((interiorOrdered (n:=n) e a c * realOut).det /
        (interiorOrdered (n:=n) e a c).det) *
      J (fun z => (TwoAerial.regular 0 z.1.val.1 z.1.val.2
        (fun i => z.2.val (.inr i))).det))
    (circle : I 1 = A.τ)
    (fubini : J (fun z => ((graph n).rows z.2.val).det) =
      I 1 * A.chart 0 n (fun x => ((graph n).rows x.val).det)) :
    A.scalar (face / A.τ ^ (Fintype.card (Slot 1 n)-1)) =
      -((A.volumes 0 n).weight (graph n)) := by
  rw [interior_outward_unit he a c hc] at restrict
  let D : TwoAerial.Integral A n := ⟨I,circle,J,face,-1,restrict,fubini⟩
  have d := TwoAerial.normalized_face A D
  change A.scalar (face / _) = A.scalar (-1) * _ at d
  simpa using d

#print axioms real_weight
#print axioms interior_weight
end CFOrientation

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

