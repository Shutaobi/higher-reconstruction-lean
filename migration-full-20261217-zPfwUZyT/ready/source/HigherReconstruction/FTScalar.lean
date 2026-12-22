import HigherReconstruction.FTHead
import HigherReconstruction.FRJets

/-!
# A central element is either of positive order or a scalar unit modulo that order
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K] {c : K}


theorem high_of_head (x : Disk.P K) (h : ∀ i, head x i = 0) : x ∈ F K 1 := by
  rw [F_iff]
  intro i w j hw
  have e : j = 0 := by omega
  have l : w = [] := List.length_eq_zero_iff.mp (by omega)
  rw [e,l,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact h i

theorem central_split (z : Disk.Quot c)
    (h : ∀ a, Commute z (arr (ideal K) (Weyl.diskArc c) a)) :
    z ∈ cut (ideal K) (Weyl.diskArc c) 1 ∨
    ∃ u : Base K, 1 - u • z ∈ cut (ideal K) (Weyl.diskArc c) 1 := by
  obtain ⟨x,rfl⟩ := surj _ _ z
  have he := head_equal x h
  by_cases e : head x 0 = 0
  · left
    exact (mem_cut _ _ _ _).mpr ⟨x,high_of_head x (fun i => (he i).trans e),rfl⟩
  · right
    let u : Base K := PowerSeries.C (head x 0)⁻¹
    refine ⟨u,(mem_cut _ _ _ _).mpr ⟨1 - u • x, high_of_head _ ?_,
      by rw [map_sub,map_one,map_smul]⟩⟩
    intro i
    rw [head,map_sub,map_smul,smul_eq_mul,map_sub,map_mul,coeff_one]
    change PowerSeries.constantCoeff (1 : Base K) -
        PowerSeries.constantCoeff (PowerSeries.C (head x 0)⁻¹) * head x i = 0
    rw [map_one,PowerSeries.constantCoeff_C,he i,inv_mul_cancel₀ e,sub_self]

theorem cut_power {x : Disk.Quot c}
    (hx : x ∈ cut (ideal K) (Weyl.diskArc c) 1) (n : ℕ) :
    x^n ∈ cut (ideal K) (Weyl.diskArc c) n := by
  induction n with
  | zero => exact in_cut_zero _
  | succ n ih => rw [pow_succ];exact in_cut_mul ih hx

theorem power_scalar {x : Disk.Quot c}
    (hx : x ∈ cut (ideal K) (Weyl.diskArc c) 1) :
    x^13 ∈ scalar (ideal K) (Disk.Quot c) := by
  have q := cut_le (low_arc c) 1 (cut_power hx 13)
  rw [pow_one] at q
  exact q

#print axioms central_split
#print axioms power_scalar
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

