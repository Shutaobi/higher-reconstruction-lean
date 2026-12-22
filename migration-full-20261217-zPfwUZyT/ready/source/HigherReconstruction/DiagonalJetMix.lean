import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Contravariant mixing of a finite family of classes. The dual matrices
give simultaneous normalization without choosing an enumeration.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet
variable {k U T X Y Z : Type*} [Field k] [Fintype U] [Fintype T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  (M : Matrix U T k) (N : Matrix T U k) (x : U → X) (y : U → Y)

def mix (M : Matrix U T k) (x : U → X) (i : T) : X := ∑ j : U, M j i • x j

theorem mix_comp (i : U) : mix N (mix M x) i = mix (M*N) x i := by
  simp only [mix,Finset.smul_sum,smul_smul,Matrix.mul_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem mix_id [DecidableEq U] (i : U) : mix (1 : Matrix U U k) x i = x i := by
  simp [mix,Matrix.one_apply]

omit [Fintype T] in
theorem mix_zero (f : X →ₗ[k] Y →ₗ[k] Z) (h : ∀ i j, f (x i) (y j) = 0) (i j : T) :
    f (mix M x i) (mix M y j) = 0 := by
  simp only [mix,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,h,
    smul_zero,Finset.sum_const_zero]

omit [Fintype T] in
theorem mix_dual [DecidableEq U] [DecidableEq T] (f : X →ₗ[k] Y →ₗ[k] Z) (u : Z)
    (h : ∀ i j, f (x i) (y j) = if i=j then u else 0) (e : N * M = 1) (i j : T) :
    f (mix N.transpose x i) (mix M y j) = if i=j then u else 0 := by
  have g (a : U) : f (x a) (mix M y j) = M a j • u := by
    rw [mix,map_sum,Finset.sum_eq_single a]
    · rw [map_smul,h,if_pos rfl]
    · intro b _ hb; rw [map_smul,h,if_neg (Ne.symm hb),smul_zero]
    · simp
  calc
    _ = (N*M) i j • u := by
      rw [mix,map_sum,LinearMap.sum_apply,Matrix.mul_apply,Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro a _
      rw [map_smul,LinearMap.smul_apply,g,Matrix.transpose_apply,smul_smul]
    _ = _ := by rw [e,Matrix.one_apply];split <;> simp

#print axioms mix_comp
#print axioms mix_zero
#print axioms mix_dual
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet
end
