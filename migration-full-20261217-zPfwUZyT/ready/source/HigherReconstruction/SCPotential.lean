import HigherReconstruction.SCSquare

/-!
# Existence of a projection to a formal line rules out a linear potential term
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Single
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open Chain Weights
open scoped Classical
variable {k J K : Type} [Field k]

open Substitution KY

variable [Fintype J]

theorem constant_derivative (i : J) (u : Free k J) :
    augFree k J (D i u 1) = c k [i] u := by
  rw [D_expand,mul_one,map_add]
  have h : Van 1 (∑ a : J, D i (tail a u) (1 * letter k a)) := by
    apply van_sum
    intro a
    rw [one_mul]
    exact D_second _ _ _ (letter_order _ _)
  rw [Van.one.mp h,add_zero]
  change c k [] (tail i u) = _
  rw [tail,fromList_eval]

theorem no_linear {u : Free k J} (h : Van 1 u) (φ : JacRing (bare u) →ₐ[k] Line k) :
    Van 2 u := by
  intro w hw
  rcases w with _|⟨i,_|⟨j,t⟩⟩
  · exact h [] Nat.zero_lt_one
  · have hd : πFree (bare u) (D i u 1) = 0 := (jac_ker _).mpr (D_generator _ _)
    rw [←constant_derivative,←same_origin (φ.comp (πFree (bare u))),AlgHom.comp_apply,
      hd,map_zero,map_zero]
  · simp only [List.length_cons] at hw;omega

#print axioms no_linear
end HigherReconstruction.PCDual.GZ.Jacobi.Single
