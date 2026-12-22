import HigherReconstruction.DiagonalAngularFaceProduct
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

namespace GroundFace
variable [LinearOrder K] {b n : ℕ} (A : Analytic K k)
variable (G : Graph b (n-1))

/-- For a two-ground cluster there are no independent inner angle
coordinates. Restriction is to the quotient graph with one merged slot. -/
structure Data where
  face : K
  sign : K
  restrict : face = sign * A.chart b (n-1) (fun x => (G.rows x.val).det)

theorem pair_dimension (h : 2 ≤ n) :
    Fintype.card (Slot b (n-1)) + 1 = Fintype.card (Slot b n) := by
  rw [Angle.dimension,Angle.dimension]
  omega

omit [CharZero k] in
theorem pair_weight (h : 2 ≤ n) (D : Data A G) :
    A.scalar (D.face / A.τ ^ (Fintype.card (Slot b n) - 1)) =
      A.scalar D.sign * (A.volumes b (n-1)).weight G := by
  rw [D.restrict,← pair_dimension (b:=b) h,Nat.add_sub_cancel,Measure.weight]
  change A.scalar (_ / _) = A.scalar _ * A.scalar (_ / _)
  rw [← map_mul,mul_div_assoc]

/- A larger pure-ground cluster has a positive-dimensional inner
coordinate. If each restricted edge form kills that coordinate, its
selected top determinant vanishes independently of any integral. -/
omit [LinearOrder K] in
theorem zero_of_inner_coordinate {d : ℕ} (h : 2 < d)
    (Q : Matrix (Fin (d-2) ⊕ Slot b (n-d+1)) (Fin (d-2) ⊕ Slot b (n-d+1)) K)
    (v : ∀ i, Q i (.inl ⟨0,by omega⟩) = 0) : Q.det = 0 :=
  Matrix.det_eq_zero_of_column_eq_zero (.inl ⟨0,by omega⟩) v

#print axioms pair_dimension
#print axioms pair_weight
#print axioms zero_of_inner_coordinate
end GroundFace

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

