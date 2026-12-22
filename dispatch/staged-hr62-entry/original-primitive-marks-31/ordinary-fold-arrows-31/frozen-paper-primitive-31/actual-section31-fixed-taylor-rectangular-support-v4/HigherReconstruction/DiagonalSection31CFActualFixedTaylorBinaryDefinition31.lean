import HigherReconstruction.OddRoofDR

/-! The reindexed finite tail of the actual fixed bracket read. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
variable {P : Palette k I}

def fixedVertexBinary31 (P : Palette k I) :
    Arrays P →ₗ[k] Arrays P →ₗ[k] Arrays P :=
  bracketL (wt true P.g) 1 1

theorem fixedVertexBinary_read31 (a b : Arrays P) :
    fixedVertexBinary31 P a b = br P .fixed 1 1 a b :=
  bracketL_eval _ _ _ _ _

#print axioms fixedVertexBinary_read31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
