import HigherReconstruction.PaperJoins.Sec033ActualEtaFreePolyvectorSourceProjection
import HigherReconstruction.OddRoofPolyBilinear

/-! Remark3.3 actual eta-free Schouten subalgebra. The derivative along
the period direction is omitted because contraction by that direction
vanishes on the original restricted input. This is not a claim that
projection from the absolute Schouten algebra is a Lie morphism. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open Finset
variable {k I : Type} [Field k] [DecidableEq I]
set_option maxHeartbeats 850000

theorem etaFree_applyCoordinate33 (i : Option I) {p : Poly k I} (hp : EtaFree33 p) :
    EtaFree33 (fun s => applyCoordinate i (p s)) := by
  intro s hs
  change applyCoordinate i (p s) = 0
  rw [hp s hs,map_zero]

theorem etaFree_contract33 (z : Labels I) (i : Option I) {p : Poly k I} (hp : EtaFree33 p) :
    EtaFree33 (contract (order z) i p) := by
  intro s hs
  rw [contract]
  split
  · rfl
  · rw [hp _ (Finset.mem_insert_of_mem hs),mul_zero]

/-- The original Euler-axis summand disappears identically on an
eta-free operand, rather than by an extra semisimplicity hypothesis. -/
theorem etaFree_contractNone33 (z : Labels I) {p : Poly k I} (hp : EtaFree33 p) :
    contract (order z) none p = 0 := by
  funext s
  rw [contract]
  split
  · rfl
  · rw [hp _ (Finset.mem_insert_self none s),mul_zero]
    rfl

theorem etaFree_wedge33 (z : Labels I) {p q : Poly k I} (hp : EtaFree33 p) (hq : EtaFree33 q) :
    EtaFree33 (wedge (order z) p q) := by
  intro s hs
  rw [wedge]
  apply Finset.sum_eq_zero
  intro a ha
  by_cases hn : none ∈ a
  · rw [hp a hn,mul_zero,zero_mul]
  · have h : none ∈ s \ a := Finset.mem_sdiff.mpr ⟨hs,hn⟩
    rw [hq _ h,mul_zero]

variable [Fintype I]

theorem etaFree_half33 (z : Labels I) {p q : Poly k I} (hp : EtaFree33 p) (hq : EtaFree33 q) :
    EtaFree33 (half z p q) := by
  intro s hs
  rw [half]
  apply Finset.sum_eq_zero
  intro i _
  exact etaFree_wedge33 z (etaFree_applyCoordinate33 i hp) (etaFree_contract33 z i hq) s hs

theorem etaFree_half_ordinary_removed33 (z : Labels I) {p q : Poly k I} (hq : EtaFree33 q) (s : Finset (Option I)) :
    half z p q s =
      ∑ i : I, wedge (order z) (fun a => applyCoordinate (some i) (p a))
        (contract (order z) (some i) q) s := by
  rw [half,Fintype.sum_option,etaFree_contractNone33 z hq]
  have h : wedge (order z) (fun a => applyCoordinate none (p a)) (0 : Poly k I) s = 0 := by
    simp [wedge]
  rw [h]
  simp

/-- Actual full relative Schouten bracket closure, for every suspended
degree and weight. -/
theorem etaFree_br33 (z : Labels I) (d b : ℤ) {p q : Poly k I}
    (hp : EtaFree33 p) (hq : EtaFree33 q) : EtaFree33 (br z d b p q) := by
  intro s hs
  rw [br_apply,Pi.sub_apply,Pi.smul_apply,
    etaFree_half33 z hp hq s hs,etaFree_half33 z hq hp s hs,smul_zero,sub_zero]

#print axioms etaFree_contractNone33
#print axioms etaFree_half_ordinary_removed33
#print axioms etaFree_br33
end HigherReconstruction.OddRoof.DiscChart.Weight
