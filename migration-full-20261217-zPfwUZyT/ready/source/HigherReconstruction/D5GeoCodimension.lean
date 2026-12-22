import HigherReconstruction.D5GeoFlag

/-!
# Codimension of the singular section, lower bound

At every prime of the singular section we construct an actual
chain of two strict specializations on V(H_c) by exhibiting a
regular sequence. This direction requires no dimension theorem.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

open GenericDoubleRoot
variable {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]

namespace Local
open Singular V Section
open MvPowerSeries (X C HasSubst substAlgHom)
local notation "𝕋" => (X t : S K)
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
local notation "𝕏" => (X x : S K)

open Height
local instance : IsDomain (S K) := NoZeroDivisors.to_isDomain _
variable (c : K)

def equation : Ideal (S K) := Ideal.span {H_c c}
def twoEquations : Ideal (S K) := addOne (addOne (equation c) (relY c)) (relZ c)

theorem H_not_yz : H_c c ∉ yzPlane c := by
  rw [ker_yz,RingHom.mem_ker,square_on_plane]
  exact pow_ne_zero _ (nonzero _)

theorem H_not_y : H_c c ∉ yLine c :=
  fun h => H_not_yz c ((show yLine c ≤ yzPlane c from le_sup_left) h)

theorem H_nonzero : (H_c c : S K) ≠ 0 :=
  fun h => H_not_y c (h.symm ▸ (yLine c).zero_mem)

theorem regular_y : NZ (equation c) (relY c) := by
  have h : NZ (⊥ : Ideal (S K)) (relY c) := by
    intro q hq
    exact (mul_eq_zero.mp (show relY c*q = 0 from hq)).resolve_left (y_nonzero c)
  have h' : NZ (addOne ⊥ (relY c)) (H_c c) := by
    rw [addOne,bot_sup_eq]
    exact NZ.prime (y_prime c) (H_not_y c)
  have e := interchange h h'
  rwa [addOne,bot_sup_eq] at e

theorem regular_z : NZ (addOne (equation c) (relY c)) (relZ c) := by
  have h := NZ.prime (y_prime c) (z_not_y c)
  have h' := NZ.prime (yz_prime c) (H_not_yz c)
  have e := interchange h h'
  rwa [addOne,yLine,sup_comm] at e

theorem lower {p : Ideal (S K)} (hp : p.IsPrime) (h : RingHom.ker (singSection c) ≤ p) :
    Two (equation c) p := by
  refine two_of_regular hp ?_ ?_ ?_ (regular_y c) (regular_z c)
  · rw [equation,Ideal.span_singleton_le_iff_mem]
    exact h (section_H_zero c)
  · exact h (section_y c)
  · exact h (section_z c)

theorem at_singular {p : Ideal (S K)} (hp : p.IsPrime) (h : relative c ≤ p) :
    Two (equation c) p :=
  lower c hp ((ker_le_radical c).trans (hp.radical_le_iff.mpr h))

theorem equation_contains_x2 : 𝕏^2 ∈ twoEquations c := by
  have h : H_c c - 𝕏^2 ∈ yzPlane c := by
    rw [ker_yz,RingHom.mem_ker,map_sub,square_on_plane,map_pow,x_both,sub_self]
  have e : twoEquations c = equation c ⊔ yzPlane c := by
    simp only [twoEquations,addOne,yzPlane,yLine,sup_assoc]
  rw [e]
  exact Submodule.mem_sup.mpr ⟨H_c c,Ideal.subset_span (by simp),_,
    (yzPlane c).neg_mem h,by ring⟩

theorem two_radical : (twoEquations c).radical = RingHom.ker (singSection c) := by
  apply le_antisymm
  · apply (RingHom.ker_isPrime _).radical_le_iff.mpr
    simp only [twoEquations,equation,addOne,sup_le_iff,Ideal.span_singleton_le_iff_mem,
      RingHom.mem_ker]
    exact ⟨⟨section_H_zero c,section_y c⟩,section_z c⟩
  · rw [← sectionIdeal_eq,sectionIdeal,Ideal.span_le]
    intro f hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl
    · exact ⟨2,equation_contains_x2 c⟩
    · apply Ideal.le_radical
      have h : Ideal.span {relY c} ≤ twoEquations c := le_sup_right.trans le_sup_left
      exact h (Ideal.subset_span (by simp))
    · apply Ideal.le_radical
      have h : Ideal.span {relZ c} ≤ twoEquations c := le_sup_right
      exact h (Ideal.subset_span (by simp))

end Local

end HigherReconstruction.D5Contact.Formal.Geometry
