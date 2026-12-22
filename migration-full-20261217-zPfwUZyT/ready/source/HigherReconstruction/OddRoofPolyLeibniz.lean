import HigherReconstruction.OddRoofPolyAssoc
import HigherReconstruction.OddRoofPolyFactorBlade
/-! The odd Leibniz identity for arbitrary formal polyvectors. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000

variable [DecidableEq I] (z : Labels I) {i : Option I} {a b : Finset (Option I)}

theorem remove (h : i ∈ a) : ∃ r, i ∉ r ∧ a = insert i r :=
  ⟨a.erase i,notMem_erase _ _,(insert_erase h).symm⟩

theorem contract_pair (i : Option I) (a b : Finset (Option I)) (x y : La k I) :
    contractL z i (wedgeL z (blade a x) (blade b y)) =
      wedgeL z (contractL z i (blade a x)) (blade b y) +
      χ k (a.card:ℤ) • wedgeL z (blade a x) (contractL z i (blade b y)) := by
  by_cases ha : i ∈ a
  · by_cases hb : i ∈ b
    · have hd : ¬Disjoint a b := fun h => disjoint_left.mp h ha hb
      rw [blade_pair,if_neg hd,map_zero]
      obtain ⟨u,hu,rfl⟩ := remove ha
      obtain ⟨t,ht,rfl⟩ := remove hb
      exact (extracted_both z hu ht x y).symm
    rw [absent z hb,wedge_zero,smul_zero,add_zero]
    obtain ⟨u,hu,rfl⟩ := remove ha
    exact extracted_left z hu hb x y
  rw [absent z ha,zero_wedge,zero_add]
  by_cases hb : i ∈ b
  · obtain ⟨t,ht,rfl⟩ := remove hb
    exact extracted_right z ha ht x y
  rw [absent z hb,wedge_zero,smul_zero,blade_pair]
  split
  · exact absent z (show i ∉ a ∪ b by simp [ha,hb]) _
  exact map_zero _

theorem contract_rule [Fintype I] {d : ℤ} {p : Poly k I} (hp : Colour d p)
    (i : Option I) (q : Poly k I) :
    contractL z i (wedgeL z p q) =
      wedgeL z (contractL z i p) q + χ k d • wedgeL z p (contractL z i q) := by
  rw [← expand p]
  simp only [map_sum,LinearMap.sum_apply,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : p a = 0
  · simp [h]
  rw [← sign_congr (k:=k) (hp a h),← expand q]
  simp only [map_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => contract_pair z i a t _ _

#print axioms contract_pair
#print axioms contract_rule
end HigherReconstruction.OddRoof.DiscChart.Weight
