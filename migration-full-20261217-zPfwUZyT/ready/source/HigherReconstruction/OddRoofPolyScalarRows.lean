import HigherReconstruction.OddRoofPolyRows
import HigherReconstruction.OddRoofPolyPure
/-! Scalar specialization of the mixed cell map. There is no
interpretation here as a full higher Taylor operator. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight.CellLink
open Finset MvPowerSeries
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ExteriorFiniteBasis
variable {k I : Type} [Field k] 
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.Series (Poly)
variable [Fintype I] [DecidableEq I] {n : ℕ}


variable (z : Labels I)

omit [DecidableEq I] in
theorem empty_tag (m : Cell I n) (T : Finset I) :
    tag (m.count none) T = ∅ ↔ m.count none = 0 ∧ T=∅ := by
  constructor
  · intro h
    have e := tag_size _ T m.once
    rw [h,card_empty] at e
    exact ⟨by omega,Finset.card_eq_zero.mp (by omega)⟩
  rintro ⟨h,rfl⟩
  simp [tag,h]

omit [DecidableEq I] in
theorem scalar_key (m : Cell I n) (b : ℤ × Finset I) :
    ((key m b).s=∅ ∧ (key m b).r=1) ↔ m.count none=0 ∧ b=(1,∅) := by
  change (tag (m.count none) b.2=∅ ∧ b.1 - (m.count none:ℤ)=1) ↔ _
  rw [empty_tag]
  constructor
  · rintro ⟨⟨h,t⟩,r⟩
    exact ⟨h,Prod.ext (by simp [h] at r;exact r) t⟩
  rintro ⟨h,rfl⟩
  simp [h]

theorem scalar_component (f : MvPowerSeries I k) (a : ℤ) (m : Cell I n) (b : ℤ × Finset I) :
    component z 2 a (source f) m b = if a = -(n:ℤ) ∧ m.count none=0 ∧ b=(1,∅) then
      -coeff (idx m) f else 0 := by
  rw [component,source_coeff]
  simp only [scalar_key]
  by_cases h : m.count none=0 ∧ b=(1,∅)
  · obtain ⟨h,rfl⟩ := h
    have o : orient z 2 (key m (1,∅)) = 2 := by simp [orient,key,tag,h,eta]
    rw [o,show χ k 2 = 1 by simp [χ]]
    simp [α,h,key,eq_comm]
  by_cases e : α m b = a
  · rw [if_pos e,if_neg h,mul_zero,if_neg (fun g => h g.2)]
  rw [if_neg e,if_neg (fun g => h g.2)]

variable [CharZero k] {W : ℕ}

def scalarIn (hW : 3 < W) (f : MvPowerSeries I k)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) : space k I W (2-1) 1 :=
  ⟨source f,mem_space.mpr ⟨pure_grade _,pure_tail hW (Submodule.neg_mem _ hf)⟩⟩

theorem scalar_rows (hW : 3 < W) (f : MvPowerSeries I k)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) (a : ℤ) (m : Cell I n) :
    (rows (d:=2) z (scalarIn hW f hf) a n).val m =
      if a = -(n:ℤ) ∧ m.count none=0 then
        (-coeff (idx m) f) • (period k 1 • (1 : Exterior k I)) else 0 := by
  apply (joint z k).repr.injective
  apply Finsupp.ext
  intro b
  rw [rows_component,show (scalarIn hW f hf).val = source f from rfl,scalar_component]
  by_cases h : a = -(n:ℤ) ∧ m.count none=0
  · rw [if_pos h,← joint_unit z,map_smul,Finsupp.smul_apply,Module.Basis.repr_self,
      Finsupp.single_apply,smul_eq_mul]
    simp [h.1,h.2,eq_comm]
  rw [if_neg h,map_zero,Finsupp.zero_apply,if_neg (fun e => h ⟨e.1,e.2.1⟩)]

#print axioms scalar_key
#print axioms scalar_component
#print axioms scalar_rows
end HigherReconstruction.OddRoof.DiscChart.Weight.CellLink
