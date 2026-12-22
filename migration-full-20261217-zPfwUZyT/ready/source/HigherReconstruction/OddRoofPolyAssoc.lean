import HigherReconstruction.OddRoofPolyBlade
import HigherReconstruction.OddRoofPolyCross
/-! Associativity of the actual wedge. The exterior list order is
fixed; no commutation sign is discarded. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


theorem reassociate {R : Type*} [CommRing R] (x y z : R) {a b c d : ℕ}
    (h : a + b = c + d) :
    (-1 : R)^a*((-1 : R)^b*x*y)*z = (-1 : R)^c*x*((-1 : R)^d*y*z) := by
  calc
    _ = (-1 : R)^(a+b)*x*y*z := by rw [pow_add]; ring
    _ = _ := by rw [h,pow_add]; ring

variable [DecidableEq I] (z : Labels I)

theorem wedge_zero (p : Poly k I) : wedgeL z p 0 = 0 := map_zero _
theorem zero_wedge (p : Poly k I) : wedgeL z 0 p = 0 := by
  rw [map_zero]
  rfl

theorem blade_assoc (a b c : Finset (Option I)) (x y t : La k I) :
    wedgeL z (wedgeL z (blade a x) (blade b y)) (blade c t) =
      wedgeL z (blade a x) (wedgeL z (blade b y) (blade c t)) := by
  by_cases h : Disjoint a b ∧ Disjoint a c ∧ Disjoint b c
  · obtain ⟨h₁,h₂,h₃⟩ := h
    have h₄ := Finset.disjoint_union_left.mpr ⟨h₂,h₃⟩
    have h₅ := Finset.disjoint_union_right.mpr ⟨h₁,h₂⟩
    rw [blade_pair,if_pos h₁,blade_pair,if_pos h₄,blade_pair,if_pos h₃,blade_pair,
      if_pos h₅,Finset.union_assoc]
    apply congrArg (blade (a ∪ (b ∪ c)))
    apply reassociate
    rw [cross_union_left z h₁,cross_union_right z a h₃]
    omega
  have left : wedgeL z (wedgeL z (blade a x) (blade b y)) (blade c t) = 0 := by
    rw [blade_pair]
    split
    · rename_i h₁
      rw [blade_pair,if_neg]
      exact fun e => h ⟨h₁,Finset.disjoint_union_left.mp e⟩
    exact zero_wedge z _
  rw [left,blade_pair]
  split
  · rename_i h₂
    rw [blade_pair,if_neg]
    intro e
    exact h ⟨(Finset.disjoint_union_right.mp e).1,(Finset.disjoint_union_right.mp e).2,h₂⟩
  exact (wedge_zero z _).symm

theorem wedge_assoc [Fintype I] (p q r : Poly k I) :
    wedgeL z (wedgeL z p q) r = wedgeL z p (wedgeL z q r) := by
  rw [← expand p]
  simp only [map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [← expand q]
  simp only [map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [← expand r]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun c _ => blade_assoc z a b c _ _ _

#print axioms reassociate
#print axioms blade_assoc
#print axioms wedge_assoc
end HigherReconstruction.OddRoof.DiscChart.Weight
