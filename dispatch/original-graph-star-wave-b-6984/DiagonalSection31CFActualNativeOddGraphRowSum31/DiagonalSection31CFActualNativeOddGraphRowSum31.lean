import HigherReconstruction.DiagonalSection31CFActualOriginalEvenPointRow31
import HigherReconstruction.OddRoofFlowGraph

/-! Disintegrate the SAME original odd graph correction, after removing
the actual odd product, into the original graph rows indexed by aerial
vertex count. Only finitely many such rows can be visible at a given
native ground arity. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism (E Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators



open Finset
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
open HigherReconstruction.OddRoof.Taylor (mu₁)
open HigherReconstruction.OddRoof.Taylor.Prism (oddPoint odd_low)

theorem printedCFOriginalOddGraphRowSum31 (P : Palette k I) (N : Graph.Network P)
    (w : List (E P)) {m : ℕ} (e : w.length ≤ m+2) :
    oddPoint P N w = ∑ n ∈ range m, printedCFOriginalGraphLiftRow31 P N true n w := by
  by_cases h : w.length < 3
  · rw [odd_low P N h]
    symm
    apply sum_eq_zero
    intro n _
    rw [printedCFOriginalGraphLiftRow31,lift,printedCFOriginalGraphCountRow31,
      Graph.vanish _ (show (w.map Prod.fst).length < 3 by rwa [List.length_map]),
      map_zero,smul_zero]
  have hz : mu₁ P w = 0 := by
    match w with
    | [] | [_] | [_,_] => simp at h
    | _::_::_::_ => rfl
  have he : 3 ≤ (w.map Prod.fst).length := by rw [List.length_map]; omega
  rw [oddPoint,Pi.sub_apply,hz,sub_zero]
  change lift true P.g P.g 1 N.m w =
    ∑ n ∈ range m, printedCFOriginalGraphLiftRow31 P N true n w
  rw [lift,N.higher he, counted_sum P _ _ (m:=m) (by rwa [List.length_map]),map_sum,smul_sum]
  rfl

#print axioms printedCFOriginalOddGraphRowSum31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
