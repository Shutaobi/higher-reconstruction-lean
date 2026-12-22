import HigherReconstruction.OddRoofPolyPath
/-! Exterior-coordinate basis over the Laurent coefficient algebra.
The expansion is finite even when a coefficient contains infinitely
many formal power-series terms. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000

variable [DecidableEq I]

def blade (a : Finset (Option I)) (x : La k I) : Poly k I :=
  fun t => if a = t then x else 0

@[simp] theorem blade_at (a : Finset (Option I)) (x : La k I) : blade a x a = x :=
  if_pos rfl

@[simp] theorem blade_zero (a : Finset (Option I)) : blade a (0 : La k I) = 0 := by
  funext t
  simp [blade]

theorem blade_plus (a : Finset (Option I)) (x y : La k I) :
    blade a (x+y) = blade a x + blade a y := by
  funext t
  by_cases h : a = t <;> simp [blade,h]

theorem blade_scale (a : Finset (Option I)) (c : k) (x : La k I) :
    blade a (c • x) = c • blade a x := by
  funext t
  by_cases h : a = t <;> simp [blade,h]

theorem expand [Fintype I] (p : Poly k I) : ∑ a, blade a (p a) = p := by
  funext t
  simp [Finset.sum_apply,blade]

variable (z : Labels I)

def wedgeL : Poly k I →ₗ[k] Poly k I →ₗ[k] Poly k I where
  toFun p := {
    toFun := wedge (order z) p
    map_add' := by
      intro q r
      funext s
      simp only [Pi.add_apply,wedge,mul_add,sum_add_distrib]
    map_smul' := by
      intro c q
      funext s
      simp only [wedge,Pi.smul_apply,mul_smul_comm,Finset.smul_sum,RingHom.id_apply] }
  map_add' := by
    intro p q
    apply LinearMap.ext
    intro r
    funext s
    change wedge (order z) (p+q) r s = wedge (order z) p r s + wedge (order z) q r s
    simp only [wedge,Pi.add_apply,mul_add,add_mul,sum_add_distrib]
  map_smul' := by
    intro c p
    apply LinearMap.ext
    intro q
    funext s
    change wedge (order z) (c • p) q s = c • wedge (order z) p q s
    simp only [wedge,Pi.smul_apply,mul_smul_comm,smul_mul_assoc,Finset.smul_sum]

def contractL (i : Option I) : Poly k I →ₗ[k] Poly k I where
  toFun := contract (order z) i
  map_add' := by
    intro p q
    funext s
    by_cases h : i ∈ s <;> simp [contract,h,mul_add]
  map_smul' := by
    intro c p
    funext s
    change contract (order z) i (c • p) s = c • contract (order z) i p s
    by_cases h : i ∈ s
    · simp [contract,h]
    rw [contract,contract,if_neg h,if_neg h,Pi.smul_apply]
    exact mul_smul_comm _ _ _

theorem wedge_apply (p q : Poly k I) (s : Finset (Option I)) :
    wedgeL z p q s = wedge (order z) p q s := rfl

theorem contract_apply (i : Option I) (p : Poly k I) (s : Finset (Option I)) :
    contractL z i p s = contract (order z) i p s := rfl

theorem blade_pair (a b : Finset (Option I)) (x y : La k I) :
    wedgeL z (blade a x) (blade b y) =
    if Disjoint a b then blade (a ∪ b) ((-1 : La k I)^cross (order z) a b*x*y) else 0 := by
  funext s
  rw [wedge_apply,wedge]
  by_cases h : a ⊆ s
  · rw [Finset.sum_eq_single_of_mem a (mem_powerset.mpr h)]
    · rw [blade_at,blade]
      by_cases e : b = s \ a
      · subst b
        rw [if_pos rfl,if_pos Finset.disjoint_sdiff,Finset.union_sdiff_of_subset h,blade_at]
      rw [if_neg e,mul_zero]
      by_cases hd : Disjoint a b
      · rw [if_pos hd,blade,if_neg]
        intro he
        subst s
        exact e (Finset.union_sdiff_cancel_left hd).symm
      rw [if_neg hd]
      rfl
    · intro c _ hc
      rw [blade,if_neg (Ne.symm hc),mul_zero,zero_mul]
  have eq : a ∪ b ≠ s := fun e => h (e ▸ Finset.subset_union_left)
  have u : (if Disjoint a b then blade (a ∪ b)
      ((-1 : La k I)^cross (order z) a b*x*y) else 0) s = 0 := by
    split
    · exact if_neg eq
    rfl
  rw [u]
  apply Finset.sum_eq_zero
  intro c hc
  have hn : a ≠ c := by rintro rfl; exact h (mem_powerset.mp hc)
  rw [blade,if_neg hn,mul_zero,zero_mul]

#print axioms expand
#print axioms wedgeL
#print axioms contractL
#print axioms blade_pair
end HigherReconstruction.OddRoof.DiscChart.Weight
