import HigherReconstruction.OddRoofFlowFirst
/-! Remove the full HKR row from both sides of the finite scalar
test. What remains is exactly the multi-vertex comparison and is
not implied by testing on repeated exterior generators. -/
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
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}


open Graph
variable {K : Type*} [Field K]

omit [CharZero k] in
theorem erase_iff {f g : ℕ → k} (e : f 0 = g 0) (m : ℕ) :
    (∑ i ∈ range m, f i) = (∑ i ∈ range m, g i) ↔
    (∑ i ∈ (range m).erase 0, f i) = ∑ i ∈ (range m).erase 0, g i := by
  by_cases h : 0 ∈ range m
  · rw [← add_sum_erase _ _ h,← add_sum_erase (range m) g h,e,add_right_inj]
  rw [erase_eq_of_notMem h]

namespace Series
variable (T : Series P W) {a b : ℕ → LP k I} {x y : LP k I}
    {r s p : ℤ} {u v : Word k I}


variable (G : Edge.Geometry K k)
  {f : MvPowerSeries I k}

def HigherRead (f : MvPowerSeries I k) : Prop :=
  ∀ (w : List (E P)) (j : E P),
    let s := (range (visible W (weight P (W:ℤ) false w j))).erase 0
    (∑ n ∈ s, T.pointRow (Weight.source f) n w j) =
    ∑ n ∈ s, angularRow P ((G.family P).actual f) n w j

def HigherRows (f : MvPowerSeries I k) : Prop :=
  ∀ (w : List (E P)) (j : E P) (n : ℕ), 1 ≤ n → n < visible W (weight P (W:ℤ) false w j) →
    T.pointRow (Weight.source f) n w j = angularRow P ((G.family P).actual f) n w j

theorem higher_of_rows (e : T.HigherRows G f) : T.HigherRead G f := by
  intro w j s
  apply sum_congr rfl
  intro n hn
  obtain ⟨g,h⟩ := mem_erase.mp hn
  exact e w j n (by omega) (mem_range.mp h)

theorem full_iff_higher (e : T.FirstRead f) :
    T.Reads f ((G.family P).actual f) ↔ T.HigherRead G f := by
  unfold Reads HigherRead
  apply forall_congr'
  intro w
  apply forall_congr'
  intro j
  exact erase_iff (f:=fun n => T.pointRow (Weight.source f) n w j)
    (g:=fun n => angularRow P ((G.family P).actual f) n w j) (by dsimp only;rw [T.first_row G e]) _

theorem star_iff_higher (hW : 3 < W)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) (e : T.FirstRead f) :
    T.star (Weight.source f) = evenPoint P ((G.family P).actual f) ↔ T.HigherRead G f :=
  (T.reads_iff _ hW hf).symm.trans (T.full_iff_higher G e)

#print axioms erase_iff
#print axioms higher_of_rows
#print axioms full_iff_higher
#print axioms star_iff_higher
end Series
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
