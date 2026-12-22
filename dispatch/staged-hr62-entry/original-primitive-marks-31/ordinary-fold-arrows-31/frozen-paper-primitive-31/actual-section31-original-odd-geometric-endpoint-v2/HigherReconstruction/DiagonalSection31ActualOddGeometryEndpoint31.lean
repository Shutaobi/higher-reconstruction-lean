import HigherReconstruction.DiagonalSection31ActualOddCovarianceClifford31
import HigherReconstruction.HHAngularEdgeCompiler

/-! The literal odd transported endpoint on the same selected family
and the same normalized polynomial. The existing graph recipe is
read on both sides, with no new graph-contact premise. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
universe u v z
variable {k : Type u} {I J : Type v} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CharZero k]
variable {K : Type z} [Field K]

theorem actualOddGeometryEndpoint31 (G : Geometry K k) (P : Palette k I) (R : Palette k J)
    (L : Unary.Strict (oddWeights k I) (oddWeights k J)) (f : MvPowerSeries J k) :
    Unary.Taylor.transfer (HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof.up L P R) (oddPoint R ((G.family R).actual f)) =
      oddPoint P ((G.family P).actual (normalized (downstairs L) f)) := by
  rw [transfer_odd_point,actualOddCovarianceClifford31,
    G.recipe.transformed_actual _ _ (G.reads P) (G.reads R) (downstairs L) f]
  rfl

#print axioms actualOddGeometryEndpoint31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
