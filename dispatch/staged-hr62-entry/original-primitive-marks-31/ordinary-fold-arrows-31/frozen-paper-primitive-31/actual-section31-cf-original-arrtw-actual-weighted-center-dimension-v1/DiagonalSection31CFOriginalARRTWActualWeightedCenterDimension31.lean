import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualWeightedCenterTangent31
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! One actual factor's dimension, using the original positive
leaf multiplicities. A Type-I independent upper factor has two
weighted mean constraints and one genuine angular radial-sphere
constraint. The surviving tangent coordinates have no extra
mirror copy. The general one-codimension weighted tangent read
also survives on the Type-II reflection fixed space. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {J : Type*} [Fintype J]

private def cf31ARRTWMeanPair31 (m : J → ℕ) : (J → ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (cf31ARRTWWeightedCenterMeanX31 m).prod (cf31ARRTWWeightedCenterMeanY31 m)

theorem cf31ARRTWWeightedCentered_finrank31 (m : J → ℕ) (j₀ : J) (hm : m j₀ ≠ 0) :
    Module.finrank ℝ (cf31ARRTWWeightedCentered31 m) + 2 = 2 * Fintype.card J := by
  classical
  let F := cf31ARRTWMeanPair31 m
  have hn : (m j₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hs : Function.Surjective F := by
    intro x
    let v (j : J) : ℝ × ℝ := if j=j₀ then (x.1 / m j₀,x.2 / m j₀) else 0
    have h₁ : (∑ j, (m j : ℝ)*(v j).1) = x.1 := by
      rw [Finset.sum_eq_single j₀]
      · simp only [v,if_pos rfl]
        exact (mul_comm _ _).trans (div_mul_cancel₀ x.1 hn)
      · intro j _ hj
        simp [v,hj]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    have h₂ : (∑ j, (m j : ℝ)*(v j).2) = x.2 := by
      rw [Finset.sum_eq_single j₀]
      · simp only [v,if_pos rfl]
        exact (mul_comm _ _).trans (div_mul_cancel₀ x.2 hn)
      · intro j _ hj
        simp [v,hj]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    exact ⟨v,Prod.ext h₁ h₂⟩
  have hK : LinearMap.ker F = cf31ARRTWWeightedCentered31 m := by
    ext x
    change (cf31ARRTWWeightedCenterMeanX31 m x,cf31ARRTWWeightedCenterMeanY31 m x) = (0,0) ↔
      cf31ARRTWWeightedCenterMeanX31 m x = 0 ∧ cf31ARRTWWeightedCenterMeanY31 m x = 0
    exact ⟨fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩,fun h => Prod.ext h.1 h.2⟩
  have dimP : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  have hF := LinearMap.finrank_range_add_finrank_ker F
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,hK,dimP,Module.finrank_pi_fintype,dimP] at hF
  simpa only [Nat.add_comm,Nat.mul_comm] using hF

theorem cf31ARRTWWeightedCenterTangent_finrank31 (m : J → ℕ)
    (U : Submodule ℝ (J → ℝ × ℝ)) (u : U)
    (hu : cf31ARRTWCenterDot31 m u.val u.val = 1) :
    Module.finrank ℝ (cf31ARRTWWeightedCenterTangent31 m U u.val) + 1 = Module.finrank ℝ U := by
  let F : U →ₗ[ℝ] ℝ := (cf31ARRTWCenterDotFunctional31 m u.val).comp U.subtype
  have e : F u = 1 := hu
  have hs : Function.Surjective F := by
    intro x
    refine ⟨x • u,?_⟩
    rw [map_smul,e]
    exact mul_one x
  have hF := LinearMap.finrank_range_add_finrank_ker F
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self] at hF
  change Module.finrank ℝ (LinearMap.ker F) + 1 = Module.finrank ℝ U
  exact (Nat.add_comm _ _).trans hF

theorem cf31ARRTWTypeIWeightedTangent_finrank31 (m : J → ℕ) (j₀ : J) (hm : m j₀ ≠ 0)
    (u : cf31ARRTWWeightedCentered31 m) (hu : cf31ARRTWCenterDot31 m u.val u.val = 1) :
    Module.finrank ℝ (cf31ARRTWWeightedCenterTangent31 m (cf31ARRTWWeightedCentered31 m) u.val) + 3 =
      2 * Fintype.card J := by
  have h := cf31ARRTWWeightedCenterTangent_finrank31 m (cf31ARRTWWeightedCentered31 m) u hu
  have d := cf31ARRTWWeightedCentered_finrank31 m j₀ hm
  omega

#print axioms cf31ARRTWWeightedCentered_finrank31
#print axioms cf31ARRTWWeightedCenterTangent_finrank31
#print axioms cf31ARRTWTypeIWeightedTangent_finrank31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
