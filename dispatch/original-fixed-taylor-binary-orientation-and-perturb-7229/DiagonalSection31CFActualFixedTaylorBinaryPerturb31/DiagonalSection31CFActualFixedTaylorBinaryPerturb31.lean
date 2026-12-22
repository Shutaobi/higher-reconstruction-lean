import HigherReconstruction.OddRoofDR

/-! Tail continuity of the true fixed degree-one bracket. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.ContactFormal.Series (Poly)
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open Finset
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {o : Labels I} {W : ℕ}

omit [CharZero k] in
theorem fixedTaylorBracketDifference31 (v z : Arrays P) :
    bracketL (wt true P.g) 1 1 (k:=k) v v -
      bracketL (wt true P.g) 1 1 (k:=k) z z =
    bracketL (wt true P.g) 1 1 (k:=k) (v-z) v +
      bracketL (wt true P.g) 1 1 (k:=k) z (v-z) := by
  let b := bracketL (wt true P.g) 1 1 (k:=k)
  change b v v - b z z = b (v-z) v + b z (v-z)
  rw [map_sub,LinearMap.sub_apply,map_sub,sub_add_sub_cancel]

omit [CharZero k] in
theorem fixedTaylorBinaryPerturb31 {M r : ℤ} {v z : Arrays P}
    (hv : v ∈ Pos P .fixed M 1) (hz : z ∈ Pos P .fixed M 1)
    (hd : v-z ∈ tail P .fixed M r 1) :
    bracketL (wt true P.g) 1 1 (k:=k) v v -
      bracketL (wt true P.g) 1 1 (k:=k) z z ∈ tail P .fixed M r 2 := by
  have hv' : v ∈ tail P .fixed M 1 1 := hv
  have hz' : z ∈ tail P .fixed M 1 1 := hz
  have p : br P .fixed 1 1 (v-z) v ∈ tail P .fixed M (r+1) 2 := tail_bracket P hd hv'
  have q : br P .fixed 1 1 z (v-z) ∈ tail P .fixed M (1+r) 2 := tail_bracket P hz' hd
  have p' : br P .fixed 1 1 (v-z) v ∈ tail P .fixed M r 2 :=
    tail_mono P (by omega : r ≤ r+1) p
  have q' : br P .fixed 1 1 z (v-z) ∈ tail P .fixed M r 2 :=
    tail_mono P (by omega : r ≤ 1+r) q
  have bp : bracketL (wt true P.g) 1 1 (k:=k) (v-z) v = br P .fixed 1 1 (v-z) v :=
    bracketL_eval _ _ _ _ _
  have bq : bracketL (wt true P.g) 1 1 (k:=k) z (v-z) = br P .fixed 1 1 z (v-z) :=
    bracketL_eval _ _ _ _ _
  rw [fixedTaylorBracketDifference31,bp,bq]
  exact Submodule.add_mem _ p' q'

#print axioms fixedTaylorBracketDifference31
#print axioms fixedTaylorBinaryPerturb31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
