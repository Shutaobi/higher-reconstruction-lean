import HigherReconstruction.OddRoofReweight
import HigherReconstruction.HHBarDiscLocal
/-! Rescaling preserves the specific single-vertex HKR₁ normalization,
with the potential multiplied by precisely the same constant. HKR₁ here
is not the all-graph formality theorem. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]

open Graph
variable {T : Palette k I}

theorem singles_changed (c : kˣ) (G : List (Summand T)) (w : List T.S) :
    correction (singles (G.map (perVertex c))) w = c.val • correction (singles G) w := by
  induction G with
  | nil => exact (smul_zero _).symm
  | cons J G ih =>
    unfold singles
    rw [List.map_cons,List.filter_cons,List.filter_cons]
    by_cases j : J.shape.valence.length = 1
    · have j' : (perVertex c J).shape.valence.length = 1 := j
      rw [if_pos (beq_iff_eq.mpr j'),if_pos (beq_iff_eq.mpr j)]
      change (perVertex c J).eval w + correction (singles (G.map (perVertex c))) w =
        c.val • (J.eval w + correction (singles G) w)
      rw [perVertex_value,ih,j,Nat.cast_one,zpow_one,smul_add]
    · have j' : (perVertex c J).shape.valence.length ≠ 1 := j
      rw [if_neg (mt beq_iff_eq.mp j'),if_neg (mt beq_iff_eq.mp j)]
      exact ih

theorem first_linear (r : k) (h : MvPowerSeries I k) (n : ℕ) (w : List T.S) :
    Graph.first T (r • h) n w = r • Graph.first T h n w := by
  rw [Graph.first,Graph.first,Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro z _
  rw [Graph.symmetrized,Graph.symmetrized,map_smul,smul_eq_mul,← mul_neg,
    mul_div_assoc,smul_smul]

theorem scaled_HKR (c : kˣ) (Y : Network T) {h : MvPowerSeries I k} (e : Y.HKR₁ h) :
    (changed c Y).HKR₁ (c.val • h) := by
  intro v hv
  rw [changed,singles_changed,e v hv,first_linear]

theorem scaled_potentials (c : kˣ) (Y : Network T) {h : MvPowerSeries I k}
    (h₃ : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k) ^ 3) (e : Y.HKR₁ h) :
    T.Potential (changed c Y).m (-(c.val • h)) ∧
      T.Potential (Smith.adjust T.g (changed c Y).m) (c.val • h) := by
  apply (changed c Y).potentials _ (scaled_HKR c Y e)
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ h₃

#print axioms singles_changed
#print axioms first_linear
#print axioms scaled_HKR
#print axioms scaled_potentials
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
