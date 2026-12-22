import HigherReconstruction.OddRoofPolyAssoc
import HigherReconstruction.OddRoofPolySign
/-! Supercommutativity, with the exterior rather than the suspended
Lie degree controlling the sign. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000

variable [DecidableEq I] (z : Labels I)
  {d b : ℤ} {p q : Poly k I}

theorem contract_colour (i : Option I) (hp : Colour d p) :
    Colour (d-1) (contractL z i p) := by
  intro s hs
  rw [contract_apply,contract] at hs
  by_cases h : i ∈ s
  · exact (hs (if_pos h)).elim
  rw [if_neg h] at hs
  have e := hp _ (right_ne_zero_of_mul hs)
  rw [card_insert_of_notMem h] at e
  omega

theorem wedge_colour (hp : Colour d p) (hq : Colour b q) :
    Colour (d+b) (wedgeL z p q) := by
  intro s hs
  rw [wedge_apply,wedge] at hs
  obtain ⟨t,ht,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hc := card_sdiff_add_card_eq_card (mem_powerset.mp ht)
  have hx := hp t (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  have hy := hq (s \ t) (right_ne_zero_of_mul h)
  omega

theorem swap_blades (hp : Colour d p) (hq : Colour b q) (a t : Finset (Option I)) :
    wedgeL z (blade a (p a)) (blade t (q t)) =
      χ k (d*b) • wedgeL z (blade t (q t)) (blade a (p a)) := by
  by_cases h : p a = 0
  · rw [h,blade_zero,wedge_zero,zero_wedge,smul_zero]
  by_cases g : q t = 0
  · rw [g,blade_zero,wedge_zero,zero_wedge,smul_zero]
  rw [blade_pair,blade_pair]
  by_cases ha : Disjoint a t
  · rw [if_pos ha,if_pos ha.symm,← blade_scale,Finset.union_comm t a]
    apply congrArg (blade (a ∪ t))
    apply sign_exchange (k:=k)
    rw [← Nat.cast_add,cross_flip z ha,Nat.cast_mul]
    exact sign_compose (hp a h) (hq t g)
  rw [if_neg ha,if_neg (fun h => ha h.symm),smul_zero]

theorem wedge_swap [Fintype I] (hp : Colour d p) (hq : Colour b q) :
    wedgeL z p q = χ k (d*b) • wedgeL z q p := by
  rw [← expand p]
  simp only [map_sum,LinearMap.sum_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← expand q]
  simp only [map_sum,LinearMap.sum_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun t _ => swap_blades z hp hq a t

#print axioms contract_colour
#print axioms wedge_colour
#print axioms swap_blades
#print axioms wedge_swap
end HigherReconstruction.OddRoof.DiscChart.Weight
