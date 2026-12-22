import HigherReconstruction.DiagonalBRTVActualQuartetShrinkCochain31

/-! Original units and homogeneous products on the actual shrunken
evaluation images, read by the same injective linear inclusion. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
universe u g
variable {k : Type u} [Field k]
variable {O : QuartetShrinkVertex31 → Type u}
variable {Seed : ∀ v, O v → O v → ℤ → Type u}
variable {l : O .word → O .common} {r : O .projective → O .common}
variable (D : ActualQuartetShrinkInputs31.{u,g} k O Seed l r)
variable (v : QuartetShrinkVertex31)

def shrunkIdent31 (A : O v) : D.shrunkGrade31 v A A 0 :=
  D.shrinkInside31 v A A 0 (D.image31_id A)

theorem shrunkIdent_read31 (A : O v) :
    D.shrunkGradeIncl31 v A A 0 (D.shrunkIdent31 v A) = (D.tab v).id A :=
  D.incl_shrinkInside31 v A A 0 (D.image31_id A)

def shrunkMulValue31 {A B C : O v} {p q n : ℤ} (e : p+q=n)
    (x : D.shrunkGrade31 v B C p) (y : D.shrunkGrade31 v A B q) :
    D.shrunkGrade31 v A C n :=
  D.shrinkInside31 v A C n (D.image31_comp e
    (D.shrunkGradeIncl_mem31 v B C p x) (D.shrunkGradeIncl_mem31 v A B q y))

theorem shrunkMulValue_read31 {A B C : O v} {p q n : ℤ} (e : p+q=n)
    (x : D.shrunkGrade31 v B C p) (y : D.shrunkGrade31 v A B q) :
    D.shrunkGradeIncl31 v A C n (D.shrunkMulValue31 v e x y) =
      (D.tab v).m e (D.shrunkGradeIncl31 v B C p x) (D.shrunkGradeIncl31 v A B q y) :=
  D.incl_shrinkInside31 v A C n (D.image31_comp e
    (D.shrunkGradeIncl_mem31 v B C p x) (D.shrunkGradeIncl_mem31 v A B q y))

def shrunkMul31 {A B C : O v} {p q n : ℤ} (e : p+q=n) :
    D.shrunkGrade31 v B C p →ₗ[k] D.shrunkGrade31 v A B q →ₗ[k] D.shrunkGrade31 v A C n := by
  refine LinearMap.mk₂ k (D.shrunkMulValue31 v e) ?_ ?_ ?_ ?_
  · intro x x' y
    apply D.shrunkGradeIncl_injective31 v A C n
    simp only [shrunkMulValue_read31, map_add, LinearMap.add_apply]
  · intro a x y
    apply D.shrunkGradeIncl_injective31 v A C n
    simp only [shrunkMulValue_read31, map_smul, LinearMap.smul_apply]
  · intro x y y'
    apply D.shrunkGradeIncl_injective31 v A C n
    simp only [shrunkMulValue_read31, map_add]
  · intro a x y
    apply D.shrunkGradeIncl_injective31 v A C n
    simp only [shrunkMulValue_read31, map_smul]

theorem shrunkMul_read31 {A B C : O v} {p q n : ℤ} (e : p+q=n)
    (x : D.shrunkGrade31 v B C p) (y : D.shrunkGrade31 v A B q) :
    D.shrunkGradeIncl31 v A C n (D.shrunkMul31 v e x y) =
      (D.tab v).m e (D.shrunkGradeIncl31 v B C p x) (D.shrunkGradeIncl31 v A B q y) :=
  D.shrunkMulValue_read31 v e x y

theorem shrunkTwist_read31 {A B : O v} {n : ℤ} (p : ℤ) (x : D.shrunkGrade31 v A B n) :
    D.shrunkGradeIncl31 v A B n (DiagonalWeights.twist p x) =
      DiagonalWeights.twist p (D.shrunkGradeIncl31 v A B n x) := by
  by_cases h : p % 2 = 0
  · simp [DiagonalWeights.twist,h]
  · simp [DiagonalWeights.twist,h]

#print axioms shrunkIdent_read31
#print axioms shrunkMul31
#print axioms shrunkMul_read31
#print axioms shrunkTwist_read31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
end
