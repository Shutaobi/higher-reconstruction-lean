import HigherReconstruction.ContactOddLaurentHom

/-! Two separate convention checks in Proposition 3.1: converting
left and right insertion signs on the same suspended tensor order,
and cancellation of intermediate degrees when lifting a parity
morphism by powers of the even period. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.Suspension

open HigherReconstruction.ContactFormal.OddLaurent
open Finset
universe u
variable {k : Type u} [Field k]

def rightCorrection (k : Type u) [Field k] (suspendedDegree : ℤ) : k :=
  parity k (1+suspendedDegree)

theorem right_insertion (left inside right : ℤ) :
    parity k right * rightCorrection k inside *
      rightCorrection k (left+(inside+1)+right) =
      -parity k left := by
  unfold rightCorrection parity
  rw [← zpow_add₀ (by norm_num : (-1:k) ≠ 0),
    ← zpow_add₀ (by norm_num : (-1:k) ≠ 0)]
  have h : right+(1+inside)+(1+(left+(inside+1)+right)) =
      left+1+((right+inside+1)+(right+inside+1)) := by ring
  rw [h, zpow_add₀ (by norm_num : (-1:k) ≠ 0)]
  have e : Even ((right+inside+1)+(right+inside+1)) := ⟨_,rfl⟩
  rw [e.neg_one_zpow,mul_one,zpow_add₀ (by norm_num : (-1:k) ≠ 0)]
  simp

theorem odd_input_disc_sign : rightCorrection k 0 = -1 := by
  simp [rightCorrection,parity]

def exponent (input degree output : ℤ) : ℤ := (input+degree-output)/2

theorem exponent_exact (input degree output : ℤ)
    (h : Even (input+degree-output)) :
    2*exponent input degree output = input+degree-output := by
  obtain ⟨c,hc⟩ := h
  unfold exponent
  rw [hc]
  omega

theorem exponent_compose (input deg₁ mid deg₂ output : ℤ)
    (h₁ : Even (input+deg₁-mid)) (h₂ : Even (mid+deg₂-output)) :
    exponent input deg₁ mid + exponent mid deg₂ output =
      exponent input (deg₁+deg₂) output := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  have h : input+(deg₁+deg₂)-output = (a+b)+(a+b) := by linarith
  unfold exponent
  rw [ha,hb,h]
  omega

variable {I : Type u}

theorem exponent_parallel (s : Finset I) (input degree middle : I → ℤ)
    (outer output : ℤ)
    (hi : ∀ j ∈ s, Even (input j+degree j-middle j))
    (hout : Even ((∑ j ∈ s, middle j)+outer-output)) :
    (∑ j ∈ s, exponent (input j) (degree j) (middle j)) +
        exponent (∑ j ∈ s, middle j) outer output =
      exponent (∑ j ∈ s, input j) ((∑ j ∈ s, degree j)+outer) output := by
  classical
  have e : ∑ j ∈ s, 2*exponent (input j) (degree j) (middle j) =
      ∑ j ∈ s, (input j+degree j-middle j) := by
    apply sum_congr rfl
    intro j hj
    exact exponent_exact _ _ _ (hi j hj)
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib] at e
  have eo := exponent_exact _ _ _ hout
  have h :
      (∑ j ∈ s, input j) + ((∑ j ∈ s, degree j)+outer) - output =
        2*((∑ j ∈ s, exponent (input j) (degree j) (middle j)) +
          exponent (∑ j ∈ s, middle j) outer output) := by linarith
  unfold exponent at h ⊢
  rw [h]
  omega

#print axioms right_insertion
#print axioms odd_input_disc_sign
#print axioms exponent_compose
#print axioms exponent_parallel
end HigherReconstruction.ContactFormal.Suspension
