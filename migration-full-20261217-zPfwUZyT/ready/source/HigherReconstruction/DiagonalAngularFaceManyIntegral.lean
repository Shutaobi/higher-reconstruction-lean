import HigherReconstruction.DiagonalAngularFaceManyGrounds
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

namespace ManyGrounds
variable [LinearOrder K]

/-- The ordered quotient chart holds all original ground marks with the
clustered mark replaced by its centre. The inner one-ground axis y is
unrestricted; the signed real chart realization is kept explicit. -/
structure FaceIntegral (A : Analytic K k) (j : Fin n) where
  product : (K × OpenChart K 0 n → K) → K
  face : K
  orient : K
  restriction : face = orient * product (fun z =>
    (selected j (standard j) 0 z.1 (fun i => z.2.val (.inr i))).det)
  fubini : product (fun z => cauchy z.1 * ((graph n).rows z.2.val).det) =
    A.axis cauchy * A.chart 0 n (fun x => ((graph n).rows x.val).det)

omit [CharZero k] in
theorem normalized (A : Analytic K k) (j : Fin n) (D : FaceIntegral A j) :
    A.scalar (D.face / A.τ ^ (Fintype.card (Slot 1 n) - 1)) =
      A.scalar D.orient * (A.volumes 0 1).weight (graph 1) *
        (A.volumes 0 n).weight (graph n) := by
  have h : (fun z : K × OpenChart K 0 n =>
      (selected j (standard j) 0 z.1 (fun i => z.2.val (.inr i))).det) =
    fun z => cauchy z.1 * ((graph n).rows z.2.val).det := by
    funext z
    rw [exact_det,determinant]
    rfl
  have dim : Fintype.card (Slot 1 n) - 1 = Fintype.card (Slot 0 n) + 1 := by
    rw [Angle.dimension,Angle.dimension]
    omega
  rw [D.restriction,h,D.fubini,A.one_axis,A.graph_weight 1,dim,pow_succ]
  norm_num only [Nat.factorial_one,Nat.cast_one,inv_one,mul_one]
  unfold Measure.weight
  change A.scalar (_ / _) = A.scalar _ * A.scalar (_ / _)
  rw [← map_mul]
  congr 1
  rw [mul_comm (_ ^ _) A.τ,← mul_assoc,mul_comm D.orient A.τ,mul_assoc,
    mul_div_mul_left _ _ A.nonzero,mul_div_assoc]

#print axioms normalized
end ManyGrounds

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

