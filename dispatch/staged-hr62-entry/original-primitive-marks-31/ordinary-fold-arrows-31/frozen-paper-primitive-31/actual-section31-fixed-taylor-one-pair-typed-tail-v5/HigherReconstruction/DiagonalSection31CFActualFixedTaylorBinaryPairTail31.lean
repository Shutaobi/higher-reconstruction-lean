import HigherReconstruction.DiagonalSection31CFActualFixedTaylorBinaryDefinition31

/-! A typed one-pair adapter: native fixed-tail bracket estimate with
no deferred instance inference through the completed Taylor rule. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open Finset
open scoped BigOperators
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
variable {P : Palette k I}

theorem fixedVertexBinary_pairTail31 {M r s : ℤ} {a b : Arrays P}
    (ha : a ∈ tail P .fixed M r 1) (hb : b ∈ tail P .fixed M s 1) :
    fixedVertexBinary31 P a b ∈ tail P .fixed M (r+s) 2 := by
  rw [fixedVertexBinary_read31]
  exact tail_bracket P (j:=.fixed) (M:=M) (s:=r) (p:=1) (q:=1) (b:=s) ha hb

#print axioms fixedVertexBinary_pairTail31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
