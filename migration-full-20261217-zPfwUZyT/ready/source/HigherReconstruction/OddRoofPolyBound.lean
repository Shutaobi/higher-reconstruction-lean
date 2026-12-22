import HigherReconstruction.OddRoofPolyBilinear
import HigherReconstruction.OddRoofPolyGlue
/-! The true shifted bracket on the coefficient polyvectors adds
weights and degrees, hence is well defined on every positive quotient.
Only the graded-arithmetic and continuity claims are made in this file. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000

variable [DecidableEq I] [Fintype I] (z : Labels I)
  {W : ℕ} {d b c e : ℤ} {p q r t : Poly k I}

theorem half_space (hp : p ∈ space k I W d c) (hq : q ∈ space k I W b e) :
    half z p q ∈ space k I W (d+b) (c+e) := by
  apply half_block z W hp hq
  intro j x y hx hy h
  exact (add_le_add hx hy).trans h.ge

theorem half_slice (hp : p ∈ slice k I W d c) (hq : q ∈ slice k I W b e) :
    half z p q ∈ slice k I W (d+b) (c+e) := by
  apply half_block z W hp hq
  intro j x y hx hy h
  exact h.trans (congrArg₂ (· + ·) hx hy)

theorem bracket_space (hp : p ∈ space k I W d c) (hq : q ∈ space k I W b e) :
    br z d b p q ∈ space k I W (d+b) (c+e) := by
  rw [br_apply]
  apply Submodule.sub_mem _ (half_space z hp hq)
  apply Submodule.smul_mem
  rw [add_comm d b,add_comm c e]
  exact half_space z hq hp

theorem bracket_slice (hp : p ∈ slice k I W d c) (hq : q ∈ slice k I W b e) :
    br z d b p q ∈ slice k I W (d+b) (c+e) := by
  rw [br_apply]
  apply Submodule.sub_mem _ (half_slice z hp hq)
  apply Submodule.smul_mem
  rw [add_comm d b,add_comm c e]
  exact half_slice z hq hp

omit [DecidableEq I] [Fintype I] in
theorem bilinear_difference {V : Type*} [AddCommGroup V] [Module k V]
    (h : V →ₗ[k] V →ₗ[k] V) (p q r t : V) :
    h p q - h r t = h (p-r) q + h r (q-t) := by
  rw [map_sub,LinearMap.sub_apply,map_sub,sub_add_sub_cancel]

theorem bracket_difference :
    br z d b p q - br z d b r t =
      br z d b (p-r) q + br z d b r (q-t) :=
  bilinear_difference (k:=k) (V:=Poly k I) (br z d b) p q r t

theorem bracket_respects (hq : q ∈ space k I W b 1) (hr : r ∈ space k I W d 1)
    (hp : p-r ∈ space k I W d c) (ht : q-t ∈ space k I W b c) :
    br z d b p q - br z d b r t ∈ space k I W (d+b) (c+1) := by
  rw [bracket_difference]
  apply Submodule.add_mem _ (bracket_space z hp hq)
  rw [add_comm c (1:ℤ)]
  exact bracket_space z hr ht

theorem half_respects (hq : q ∈ space k I W b 1) (hr : r ∈ space k I W d 1)
    (hp : p-r ∈ space k I W d c) (ht : q-t ∈ space k I W b c) :
    half z p q - half z r t ∈ space k I W (d+b) (c+1) := by
  have e : half z (p-r) q + half z r (q-t) = half z p q - half z r t := by
    exact (bilinear_difference (k:=k) (V:=Poly k I) (halfL z) p q r t).symm
  rw [← e]
  apply Submodule.add_mem _ (half_space z hp hq)
  rw [add_comm c (1:ℤ)]
  exact half_space z hr ht

#print axioms half_space
#print axioms half_slice
#print axioms bracket_space
#print axioms bracket_slice
#print axioms bracket_difference
#print axioms bracket_respects
#print axioms half_respects
end HigherReconstruction.OddRoof.DiscChart.Weight
