import HigherReconstruction.OddRoofPolyBound
/-! Exact normalization of the MC and interval equations for the
degree-shifted bracket. In particular the coefficient of dτ has
the convention γ̇ = [γ,ξ], without replacing ξ by its negative. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000

variable [DecidableEq I] [Fintype I] [CharZero k] (z : Labels I)
  {W : ℕ} {G F : Poly k I} (p : ℕ → Poly k I)

theorem normalize (x : Poly k I) : (2:k)⁻¹ • br z 1 1 x x = half z x x := by
  rw [curvature,← two_smul k,inv_smul_smul₀ (by norm_num : (2:k) ≠ 0)]

theorem normalize_sum (n : ℕ) :
    (2:k)⁻¹ • (∑ u ∈ antidiagonal n, br z 1 1 (p u.2) (p u.1)) =
      ∑ u ∈ antidiagonal n, half z (p u.2) (p u.1) := by
  simp only [curvature,Finset.sum_add_distrib]
  have h : (∑ u ∈ antidiagonal n, half z (p u.1) (p u.2)) =
      ∑ u ∈ antidiagonal n, half z (p u.2) (p u.1) :=
    Finset.Nat.sum_antidiagonal_swap (n:=n) (f:=fun u => half z (p u.2) (p u.1))
  rw [h,← two_smul k,inv_smul_smul₀ (by norm_num : (2:k) ≠ 0)]

theorem point_iff (x : Poly k I) :
    Point z W x ↔ x ∈ space k I W 1 1 ∧ (2:k)⁻¹ • br z 1 1 x x = 0 := by
  rw [Point,mem_space,normalize,funext_iff (f:=half z x x),and_assoc]
  rfl

theorem step_iff :
    Nonempty (Step z W G F) ↔
      ∃ a b : ℕ → Poly k I, Time W 1 a ∧ Time W 0 b ∧ a 0 = G ∧ AtOne W a F ∧
        (∀ n, (2:k)⁻¹ • (∑ u ∈ antidiagonal n, br z 1 1 (a u.2) (a u.1)) = 0) ∧
        (∀ n, ((n+1:ℕ):k) • a (n+1) = ∑ u ∈ antidiagonal n, br z 1 0 (a u.2) (b u.1)) := by
  constructor
  · rintro ⟨h⟩
    refine ⟨h.p,h.q,h.closed,h.field,h.initial,h.final,?_,?_⟩
    · intro n
      rw [normalize_sum]
      funext s
      rw [Finset.sum_apply]
      exact h.master n s
    intro n
    funext s
    simp only [mixed,Pi.smul_apply,Finset.sum_apply]
    exact h.gauge n s
  rintro ⟨a,b,ha,hb,hg,hf,hc,he⟩
  refine ⟨⟨a,b,ha,hb,?_,?_,hg,hf⟩⟩
  · intro n s
    have e := hc n
    rw [normalize_sum] at e
    have eq := congrFun e s
    rw [Finset.sum_apply] at eq
    exact eq
  intro n s
  have e := congrFun (he n) s
  simp only [mixed,Pi.smul_apply,Finset.sum_apply] at e
  exact e

#print axioms normalize
#print axioms normalize_sum
#print axioms point_iff
#print axioms step_iff
end HigherReconstruction.OddRoof.DiscChart.Weight
