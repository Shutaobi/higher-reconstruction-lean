import Mathlib.LinearAlgebra.Dual.Defs
import HigherReconstruction.FEMove
import HigherReconstruction.FDStrict

/-!
# Finite free covectors detect arbitrary parameter-ideal cuts coordinate by coordinate
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth.Trace
open IsLocalRing
open scoped Classical
universe u
variable {R M N F G : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G]



variable {n : ℕ}

theorem detect_free (l : List R) (f : Module.Dual R (Fin n → R))
    (h : ∀ y, f y ∈ part l R) : f ∈ part l _ := by
  classical
  let e (i : Fin n) : Fin n → R := Pi.single i (1:R)
  have display : f = ∑ i : Fin n, f (e i) •
      (LinearMap.proj i : Module.Dual R (Fin n → R)) := by
    apply LinearMap.ext
    intro y
    have split : ∑ i : Fin n, y i • e i = y := by
      apply Eq.trans _ (Finset.univ_sum_single y)
      apply Finset.sum_congr rfl
      intro j _
      funext k
      by_cases h : k = j
      · subst k; simp [e]
      · simp [e,Pi.single_eq_of_ne h]
    calc
      f y = f (∑ i : Fin n, y i • e i) := congrArg f split.symm
      _ = _ := by
        rw [map_sum,LinearMap.sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
        rfl
  rw [display]
  apply Submodule.sum_mem
  intro i _
  have a := h (e i)
  rw [scalar] at a
  exact Submodule.smul_mem_smul a (Submodule.mem_top : (LinearMap.proj i :
    Module.Dual R (Fin n → R)) ∈ (⊤ : Submodule R _))

theorem dual_free (l : List R) (h : Weak R l) :
    Weak (Module.Dual R (Fin n → R)) l := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [Weak] at h ⊢
    refine ⟨ih h.1,fun f hf => detect_free l f ?_⟩
    intro y
    apply h.2
    exact maps _ (LinearMap.applyₗ (R:=R) (M:=Fin n → R) (M₂:=R) y) hf

#print axioms detect_free
#print axioms dual_free

end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth.Trace

