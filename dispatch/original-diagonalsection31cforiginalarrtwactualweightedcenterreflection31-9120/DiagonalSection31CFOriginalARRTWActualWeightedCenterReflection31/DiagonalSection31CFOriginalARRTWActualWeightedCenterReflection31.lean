import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualWeightedCenterHemisphere31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWConjugateEllipsoid31
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! The original Type-II flattened center constraints are linear:
weighted summed real and imaginary coordinates vanish, and the
canonical involution is paired by reflection. The weighted
hemisphere maps preserve this very carrier by addition and real
scaling. A Type-I unconstrained factor uses the same mean planes
without imposing a false reflection on its independent upper copy. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {J : Type*} [Fintype J]

def cf31ARRTWWeightedCenterMeanX31 (m : J → ℕ) : (J → ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑ j : J, (m j : ℝ) * (z j).1
  map_add' x y := by
    change (∑ j : J, (m j : ℝ) * ((x j).1+(y j).1)) =
      (∑ j : J, (m j : ℝ) * (x j).1)+(∑ j : J, (m j : ℝ) * (y j).1)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change (m j : ℝ)*((x j).1+(y j).1) = _
    ring
  map_smul' r x := by
    change (∑ j : J, (m j : ℝ) * (r*(x j).1)) = r * (∑ j : J, (m j : ℝ) * (x j).1)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

def cf31ARRTWWeightedCenterMeanY31 (m : J → ℕ) : (J → ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑ j : J, (m j : ℝ) * (z j).2
  map_add' x y := by
    change (∑ j : J, (m j : ℝ) * ((x j).2+(y j).2)) =
      (∑ j : J, (m j : ℝ) * (x j).2)+(∑ j : J, (m j : ℝ) * (y j).2)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change (m j : ℝ)*((x j).2+(y j).2) = _
    ring
  map_smul' r x := by
    change (∑ j : J, (m j : ℝ) * (r*(x j).2)) = r * (∑ j : J, (m j : ℝ) * (x j).2)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

def cf31ARRTWBarLinear31 : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun := bar
  map_add' x y := by
    apply Prod.ext
    · rfl
    · exact neg_add _ _
  map_smul' r x := by
    apply Prod.ext
    · rfl
    · change -(r*x.2) = r*(-x.2)
      exact (mul_neg _ _).symm

def cf31ARRTWCenterReflection31 (σ : J ≃ J) : (J → ℝ × ℝ) →ₗ[ℝ] (J → ℝ × ℝ) where
  toFun x j := x (σ j) - cf31ARRTWBarLinear31 (x j)
  map_add' x y := by
    funext j
    change (x (σ j)+y (σ j))-cf31ARRTWBarLinear31 (x j+y j) =
      (x (σ j)-cf31ARRTWBarLinear31 (x j))+(y (σ j)-cf31ARRTWBarLinear31 (y j))
    rw [map_add]
    abel
  map_smul' r x := by
    funext j
    change r • x (σ j)-cf31ARRTWBarLinear31 (r • x j) =
      r • (x (σ j)-cf31ARRTWBarLinear31 (x j))
    rw [map_smul,smul_sub]

def cf31ARRTWWeightedCentered31 (m : J → ℕ) : Submodule ℝ (J → ℝ × ℝ) :=
  LinearMap.ker (cf31ARRTWWeightedCenterMeanX31 m) ⊓ LinearMap.ker (cf31ARRTWWeightedCenterMeanY31 m)

def cf31ARRTWWeightedCenteredReflected31 (m : J → ℕ) (σ : J ≃ J) : Submodule ℝ (J → ℝ × ℝ) :=
  cf31ARRTWWeightedCentered31 m ⊓ LinearMap.ker (cf31ARRTWCenterReflection31 σ)

theorem cf31ARRTWWeightedCenteredReflected_mem31 (m : J → ℕ) (σ : J ≃ J) (x : J → ℝ × ℝ) :
    x ∈ cf31ARRTWWeightedCenteredReflected31 m σ ↔
      (∑ j : J, (m j : ℝ) * (x j).1) = 0 ∧
      (∑ j : J, (m j : ℝ) * (x j).2) = 0 ∧ ∀ j, x (σ j) = bar (x j) := by
  change ((∑ j : J, (m j : ℝ) * (x j).1) = 0 ∧
     (∑ j : J, (m j : ℝ) * (x j).2) = 0) ∧
      cf31ARRTWCenterReflection31 σ x = 0 ↔ _
  constructor
  · rintro ⟨⟨hx,hy⟩,he⟩
    exact ⟨hx,hy,fun j => sub_eq_zero.mp (congrFun he j)⟩
  · rintro ⟨hx,hy,he⟩
    exact ⟨⟨hx,hy⟩,funext (fun j => sub_eq_zero.mpr (he j))⟩

theorem cf31ARRTWCenterOrthogonal_memSubmodule31 (m : J → ℕ) (U : Submodule ℝ (J → ℝ × ℝ))
    {u x : J → ℝ × ℝ} (hu : u ∈ U) (hx : x ∈ U) : cf31ARRTWCenterOrthogonal31 m u x ∈ U :=
  U.sub_mem hx (U.smul_mem _ hu)

theorem cf31ARRTWCenterHemisphere_memSubmodule31 (m : J → ℕ) (U : Submodule ℝ (J → ℝ × ℝ))
    {u v : J → ℝ × ℝ} (hu : u ∈ U) (hv : v ∈ U) : cf31ARRTWCenterHemisphere31 m u v ∈ U :=
  U.add_mem hv (U.smul_mem _ hu)

#print axioms cf31ARRTWWeightedCenteredReflected_mem31
#print axioms cf31ARRTWCenterOrthogonal_memSubmodule31
#print axioms cf31ARRTWCenterHemisphere_memSubmodule31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
