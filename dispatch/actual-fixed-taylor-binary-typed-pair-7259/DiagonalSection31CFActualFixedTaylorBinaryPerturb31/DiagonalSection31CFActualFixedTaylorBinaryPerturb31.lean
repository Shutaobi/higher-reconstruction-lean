import HigherReconstruction.DiagonalSection31CFActualFixedTaylorBinaryPairTail31
import HigherReconstruction.DiagonalSection31CFActualFixedTaylorBinaryMembership31

/-! Perturbation of the same actual fixed bracket within a given tail. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open Finset
open scoped BigOperators
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
variable {P : Palette k I}

theorem fixedTaylorBinaryPerturb31 {M r : ℤ} {v z : Arrays P}
    (hv : v ∈ Pos P .fixed M 1) (hz : z ∈ Pos P .fixed M 1)
    (hd : v-z ∈ tail P .fixed M r 1) :
    fixedVertexBinary31 P v v - fixedVertexBinary31 P z z ∈ tail P .fixed M r 2 := by
  have hv' : v ∈ tail P .fixed M 1 1 := hv
  have hz' : z ∈ tail P .fixed M 1 1 := hz
  have p : fixedVertexBinary31 P (v-z) v ∈ tail P .fixed M (r+1) 2 :=
    fixedVertexBinary_pairTail31 hd hv'
  have q : fixedVertexBinary31 P z (v-z) ∈ tail P .fixed M (1+r) 2 :=
    fixedVertexBinary_pairTail31 hz' hd
  have p' : fixedVertexBinary31 P (v-z) v ∈ tail P .fixed M r 2 :=
    tail_mono P (by omega : r ≤ r+1) p
  have q' : fixedVertexBinary31 P z (v-z) ∈ tail P .fixed M r 2 :=
    tail_mono P (by omega : r ≤ 1+r) q
  exact fixedVertexPerturbMem31 (tail P .fixed M r 2) (fixedVertexBinary31 P) v z p' q'

#print axioms fixedTaylorBinaryPerturb31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
