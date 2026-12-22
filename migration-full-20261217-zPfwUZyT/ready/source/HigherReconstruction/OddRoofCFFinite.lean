import HigherReconstruction.OddRoofCFMatch
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

namespace CFSource

open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open Weight (Labels eta theta aboveCount belowCount χ wedgeL blade contractL dL Grade Colour)

variable {i j t : Key I} {X Y : LP k I} 


/-- The bilateral raw edge has exactly the finite re-expansion used for
the internal source face. There is no assumption discarding zero rows. -/
theorem collision (hw : 1 < W) (o : Labels I) (k : Type) [Field k] (i j : Key I) :
    bilateral o (deg i+1) (deg j+1) (ordinary k o i) (ordinary k o j) =
      ∑ t ∈ lane I hw (deg i+deg j) (wt W i + wt W j), B o k i j t • ordinary k o t := by
  rw [raw_pair,exact_expansion hw (pair_slice (W:=W) o k i j),map_sum,← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro t _
  rw [match_entry,ordinary_eq,Weight.negPoly,map_smul]

theorem support (o : Labels I) (k : Type) [Field k] (i j t : Key I)
    (h : B o k i j t ≠ 0) :
    t.r = i.r+j.r ∧ deg t = deg i+deg j ∧
      ∀ W, wt W t = wt W i + wt W j := by
  rw [match_entry,neg_ne_zero] at h
  have g (W : ℕ) : deg t = deg i + deg j ∧ wt W t = wt W i + wt W j := by
    by_contra hn
    exact h (pair_slice (W:=W) o k i j t hn)
  exact ⟨Sym.Power.Slice.Bar.Square.additive_period o i j t h,(g 2).1,fun W => (g W).2⟩

theorem collision_polynomial (hw : 1 < W) (o : Labels I) (k : Type) [Field k]
    (i j : Key I) (hi : 0 ≤ i.r) (hj : 0 ≤ j.r) :
    bilateral o (deg i+1) (deg j+1) (ordinary k o i) (ordinary k o j) =
      ∑ t ∈ (lane I hw (deg i+deg j) (wt W i + wt W j)).filter (fun t => 0 ≤ t.r),
        B o k i j t • ordinary k o t := by
  rw [collision hw]
  symm
  apply sum_subset (filter_subset _ _)
  intro t ht htn
  have h : B o k i j t = 0 := by
    by_contra hn
    have e := (support o k i j t hn).1
    exact htn (mem_filter.mpr ⟨ht,by omega⟩)
  rw [h,zero_smul]

#print axioms collision
#print axioms support
#print axioms collision_polynomial
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
