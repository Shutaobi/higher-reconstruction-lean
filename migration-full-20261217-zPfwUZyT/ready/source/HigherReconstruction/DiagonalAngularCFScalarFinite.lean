import HigherReconstruction.DiagonalAngularCFScalarExterior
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

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
namespace HigherReconstruction.ContactFormal.HKR.CF.Coefficients
open HigherReconstruction.Characteristic.K.HExt
open scoped Classical
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000
variable {k h I J : Type} [Field k] [Field h] [Fintype I] [DecidableEq I] [Fintype J]
variable (f : k →+* h)
variable {B : J → Type} [∀ j, Fintype (B j)]

/-- Different slots may be finite spaces of distinct fixed degree and
order. Freezing homogeneous monomial bases keeps all Koszul exponents
fixed. Complexification is a finite product of the scalar expansions;
it does not form an infinite tensor product of series. -/
def liftBlock (c : (∀ j, B j) → Exterior k I) (x : ∀ j, B j → h) : Exterior h I :=
  ∑ b : ∀ j, B j, (∏ j, x j (b j)) • map f (c b)

omit [Fintype I] [DecidableEq I] in
theorem liftBlock_eq (c d : (∀ j, B j) → Exterior k I)
    (e : ∀ b, c b = d b) (x : ∀ j, B j → h) : liftBlock f c x = liftBlock f d x := by
  simp only [liftBlock,e]

omit [Fintype I] [DecidableEq I] in
theorem liftBlock_map (c : (∀ j, B j) → Exterior k I) (x : ∀ j, B j → k) :
    liftBlock f c (fun j b => f (x j b)) =
      map f (∑ b : ∀ j, B j, (∏ j, x j (b j)) • c b) := by
  rw [liftBlock,map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [scalar_smul,map_prod]

#print axioms liftBlock_eq
#print axioms liftBlock_map
end HigherReconstruction.ContactFormal.HKR.CF.Coefficients
end


