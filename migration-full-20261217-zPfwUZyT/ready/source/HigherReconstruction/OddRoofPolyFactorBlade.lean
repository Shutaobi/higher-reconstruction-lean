import HigherReconstruction.OddRoofPolyFactor
import HigherReconstruction.OddRoofPolyContract
/-! The odd Leibniz identity on exterior blades. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000

variable [DecidableEq I] (z : Labels I) {i : Option I} {a b : Finset (Option I)}

theorem extracted_left (ha : i ∉ a) (hb : i ∉ b) (x y : La k I) :
    contractL z i (wedgeL z (blade (insert i a) x) (blade b y)) =
      wedgeL z (contractL z i (blade (insert i a) x)) (blade b y) := by
  rw [blade_pair,inserted z ha,blade_pair]
  by_cases h : Disjoint a b
  · rw [if_pos (Finset.disjoint_insert_left.mpr ⟨hb,h⟩),if_pos h,insert_union,
      inserted z (show i ∉ a ∪ b by simp [ha,hb]),below_union z i h,
      cross_insert_left z ha,factor_left]
  rw [if_neg (fun e => h (Finset.disjoint_insert_left.mp e).2),if_neg h,map_zero]

theorem extracted_right (ha : i ∉ a) (hb : i ∉ b) (x y : La k I) :
    contractL z i (wedgeL z (blade a x) (blade (insert i b) y)) =
      χ k a.card • wedgeL z (blade a x) (contractL z i (blade (insert i b) y)) := by
  rw [blade_pair,inserted z hb,blade_pair]
  by_cases h : Disjoint a b
  · rw [if_pos (Finset.disjoint_insert_right.mpr ⟨ha,h⟩),if_pos h,union_insert,
      inserted z (show i ∉ a ∪ b by simp [ha,hb]),below_union z i h,
      cross_insert_right z a hb,← blade_scale,factor_right (k:=k) (partition z ha)]
  rw [if_neg (fun e => h (Finset.disjoint_insert_right.mp e).2),if_neg h,map_zero,smul_zero]

theorem extracted_both (ha : i ∉ a) (hb : i ∉ b) (x y : La k I) :
    wedgeL z (contractL z i (blade (insert i a) x)) (blade (insert i b) y) +
      χ k ((insert i a).card:ℤ) • wedgeL z (blade (insert i a) x)
        (contractL z i (blade (insert i b) y)) = 0 := by
  rw [inserted z ha,inserted z hb,blade_pair,blade_pair]
  by_cases h : Disjoint a b
  · rw [if_pos (Finset.disjoint_insert_right.mpr ⟨ha,h⟩),
      if_pos (Finset.disjoint_insert_left.mpr ⟨hb,h⟩),union_insert,insert_union,
      cross_insert_right z a hb,cross_insert_left z ha,← blade_scale,← blade_plus,
      card_insert_of_notMem ha,factor_collision (k:=k) (partition z ha),blade_zero]
  rw [if_neg (fun e => h (Finset.disjoint_insert_right.mp e).2),
    if_neg (fun e => h (Finset.disjoint_insert_left.mp e).2),smul_zero,zero_add]

#print axioms extracted_left
#print axioms extracted_right
#print axioms extracted_both
end HigherReconstruction.OddRoof.DiscChart.Weight
