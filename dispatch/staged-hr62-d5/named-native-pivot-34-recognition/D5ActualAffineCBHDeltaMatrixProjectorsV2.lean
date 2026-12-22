import D5ActualAffineCBHDeltaMatrixMoments
import Mathlib.Tactic.FinCases

/-! The size-eight trace-zero model respects path idempotents and
all source/target restrictions, including both extending arrows. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.DeltaMatrices
open Edge

universe u
variable (R : Type u) [CommRing R]
attribute [local simp] mul_add add_mul

theorem ortho (i j : Option V) :
    E R i * E R j = if i = j then E R i else 0 := by
  rcases i with _ | i <;> rcases j with _ | j
  · simp [E]
  · fin_cases j <;> simp (config := {decide := true}) [E]
  · fin_cases i <;> simp (config := {decide := true}) [E]
  · fin_cases i <;> fin_cases j <;> simp (config := {decide := true}) [E]

theorem vertexUnit :
    E R none + (E R (some 0) + E R (some 1) + E R (some 2) + E R (some 3) + E R (some 4)) = 1 := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    fin_cases i <;> simp (config := {decide := true}) [E, Matrix.single]
  · have hs (k : Fin 8) : Matrix.single k k (1 : R) i j = 0 :=
      Matrix.single_apply_of_ne k k (1 : R) i j (fun h => hij (h.1.symm.trans h.2))
    simp [E, hs, hij]

variable {R}
variable (lam : Option V → R)

theorem source (a : Edge) : E R (some (src a)) * X lam a = X lam a := by
  cases a <;> simp (config := {decide := true}) [E, X, src]

theorem target (a : Edge) : X lam a * E R (some (src (rev a))) = X lam a := by
  cases a <;> simp (config := {decide := true}) [E, X, src, rev]

theorem sourceU : E R none * U R = U R := by simp [E, U]
theorem targetU : U R * E R (some 1) = U R := by
  simp (config := {decide := true}) [E, U]

theorem sourceZ : E R (some 1) * Z lam = Z lam := by
  simp (config := {decide := true}) [E, Z]
theorem targetZ : Z lam * E R none = Z lam := by simp [E, Z]

#print axioms ortho
#print axioms vertexUnit
#print axioms source
#print axioms target
#print axioms sourceU
#print axioms targetU
#print axioms sourceZ
#print axioms targetZ
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.DeltaMatrices
