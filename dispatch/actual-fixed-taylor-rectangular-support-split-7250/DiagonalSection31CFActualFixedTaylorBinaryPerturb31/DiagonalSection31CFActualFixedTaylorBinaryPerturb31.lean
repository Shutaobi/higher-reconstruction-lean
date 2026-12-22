import HigherReconstruction.DiagonalSection31CFActualFixedTaylorBinaryDefinition31

/-! Perturbation of the same actual fixed bracket within a given tail. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open Finset
open scoped BigOperators
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
variable {P : Palette k I}

theorem fixedTaylorBracketDifference31 (v z : Arrays P) :
    fixedVertexBinary31 P v v - fixedVertexBinary31 P z z =
      fixedVertexBinary31 P (v-z) v + fixedVertexBinary31 P z (v-z) := by
  rw [map_sub,LinearMap.sub_apply,map_sub,sub_add_sub_cancel]

theorem fixedTaylorBinaryPerturb31 {M r : ℤ} {v z : Arrays P}
    (hv : v ∈ Pos P .fixed M 1) (hz : z ∈ Pos P .fixed M 1)
    (hd : v-z ∈ tail P .fixed M r 1) :
    fixedVertexBinary31 P v v - fixedVertexBinary31 P z z ∈ tail P .fixed M r 2 := by
  have hv' : v ∈ tail P .fixed M 1 1 := hv
  have hz' : z ∈ tail P .fixed M 1 1 := hz
  have p : br P .fixed 1 1 (v-z) v ∈ tail P .fixed M (r+1) 2 := tail_bracket P hd hv'
  have q : br P .fixed 1 1 z (v-z) ∈ tail P .fixed M (1+r) 2 := tail_bracket P hz' hd
  have p' : br P .fixed 1 1 (v-z) v ∈ tail P .fixed M r 2 :=
    tail_mono P (by omega : r ≤ r+1) p
  have q' : br P .fixed 1 1 z (v-z) ∈ tail P .fixed M r 2 :=
    tail_mono P (by omega : r ≤ 1+r) q
  rw [fixedTaylorBracketDifference31,fixedVertexBinary_read31,fixedVertexBinary_read31]
  exact Submodule.add_mem _ p' q'

#print axioms fixedTaylorBracketDifference31
#print axioms fixedTaylorBinaryPerturb31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
