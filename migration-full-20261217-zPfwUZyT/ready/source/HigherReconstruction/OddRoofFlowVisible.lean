import HigherReconstruction.OddRoofFlowDepth
import HigherReconstruction.OddRoofFlowSector
/-! Exact finite equality criterion for a cubic scalar and a graph
correction. The same output word and period are used on each side.
There is no test confined to words of exterior generators. -/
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

def visible (W : ℕ) (b : ℤ) : ℕ := (b / ((W:ℤ)-3)).toNat

theorem visible_lt {b : ℤ} (hW : 3 < W) {n : ℕ}
    (h : ((W:ℤ)-3)*((n:ℤ)+1) ≤ b) : n < visible W b := by
  rw [mul_comm] at h
  have := (Int.le_ediv_iff_mul_le (by omega : 0 < (W:ℤ)-3)).mpr h
  unfold visible
  omega

omit [CharZero k] in
theorem invisible {b : ℤ} {m : ℕ} {v : ℕ → k} (hW : 3 < W)
    (hm : visible W b ≤ m) (hv : ∀ n : ℕ, v n ≠ 0 → ((W:ℤ)-3)*((n:ℤ)+1) ≤ b) :
    (∑ i ∈ range m, v i) = ∑ i ∈ range (visible W b), v i := by
  symm
  exact sum_subset (range_mono hm) fun n _ hn =>
    Classical.byContradiction fun e => hn (mem_range.mpr (visible_lt hW (hv n e)))

variable (P : Palette k I) (N : Network P)

theorem angular_read (hW : 3 < W) (w : List (E P)) (j : E P) :
    evenPoint P N w j = ∑ i ∈ range (visible W (weight P (W:ℤ) false w j)),
      angularRow P N i w j := by
  let b := weight P (W:ℤ) false w j
  let m := max w.length (visible W b)
  rw [actual_sum P N w (m:=m) (by dsimp [m];omega),Finsupp.finset_sum_apply]
  exact invisible (v:=fun i => angularRow P N i w j) hW (le_max_right _ _)
    (fun _ => angular_estimate P N hW)

variable {P}
namespace Series
variable (T : Series P W) {a b : ℕ → LP k I} {x y : LP k I}
    {r s p : ℤ} {u v : Word k I}

variable {f : MvPowerSeries I k}

theorem pure_read (hW : 3 < W) (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (w : List (E P)) (j : E P) :
    T.star (Weight.source f) w j = ∑ i ∈ range (visible W (weight P (W:ℤ) false w j)),
      T.pointRow (Weight.source f) i w j := by
  let b := weight P (W:ℤ) false w j
  let m := max b.toNat (visible W b)
  have h : Weight.source f ∈ Weight.Pos k I W 1 :=
    Weight.space_mono (by omega : 1 ≤ (W:ℤ)-3) (scalar_depth hW hf)
  rw [star,(T.point_grows h).read w j (m:=m) (by change b ≤ (m:ℤ);dsimp [m];omega)]
  exact invisible (v:=fun i => T.pointRow (Weight.source f) i w j) hW
    (le_max_right _ _) (fun _ => T.point_estimate hW hf)

def Reads (f : MvPowerSeries I k) (N : Network P) : Prop :=
  ∀ (w : List (E P)) (j : E P),
    (∑ i ∈ range (visible W (weight P (W:ℤ) false w j)), T.pointRow (Weight.source f) i w j) =
    ∑ i ∈ range (visible W (weight P (W:ℤ) false w j)), angularRow P N i w j

theorem reads_iff (N : Network P) (hW : 3 < W)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    T.Reads f N ↔ T.star (Weight.source f) = evenPoint P N := by
  unfold Reads
  simp only [← T.pure_read hW hf,← angular_read P N hW]
  exact ⟨fun e => funext fun w => Finsupp.ext (e w),fun e w j => by rw [e]⟩

theorem reads_of_rows (N : Network P)
    (e : ∀ (w : List (E P)) (j : E P) (i : ℕ), i < visible W (weight P (W:ℤ) false w j) →
      T.pointRow (Weight.source f) i w j = angularRow P N i w j) :
    T.Reads f N :=
  fun w j => sum_congr rfl fun i hi => e w j i (mem_range.mp hi)

#print axioms visible_lt
#print axioms invisible
#print axioms angular_read
#print axioms pure_read
#print axioms reads_iff
#print axioms reads_of_rows
end Series
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
