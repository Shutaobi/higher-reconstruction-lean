import HigherReconstruction.HR67GZOriginalOutputDegreeCuts

/-! Weight n of the original completed differential reads weight n+1
of the same input. This is the full coefficient map, not finite support. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open CompletedPathProduct (wordDegree)
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}
variable (E : CoefficientDifferential (k:=k) q)

theorem originalWeightSlice_chart (n : ℕ) (z : Dual k (Test k I J q)) :
    originalWeightSlice n (chart.values z) =
      chart.values (transpose (E.discreteModel.proj (-(n : ℤ))) z) := by
  funext p
  change (if wordDegree q p.arrows = n then chart.values z p else 0) =
    z (pick k I J q (-(n : ℤ)) (test k I J q p))
  rw [pick_test]
  by_cases h : wordDegree q p.arrows = n
  · have h' : degree I J q p = -(n : ℤ) := by simp only [degree,h]
    rw [if_pos h,if_pos h']
    exact chart_test z p
  · have h' : degree I J q p ≠ -(n : ℤ) := by
      intro he
      unfold degree at he
      omega
    rw [if_neg h,if_neg h',map_zero]

theorem originalDifferential_same_output_degree (n : ℕ) (x : q.Path → k) :
    originalWeightSlice n (E.d x) = E.d (originalWeightSlice (n+1) x) := by
  obtain ⟨z,rfl⟩ := chart.values.surjective x
  let A := E.discreteModel
  have h :
      transpose (A.proj (-(n : ℤ))) (A.pc.d z) =
        A.pc.d (transpose (A.proj (-((n+1 : ℕ) : ℤ))) z) := by
    apply LinearMap.ext
    intro p
    change z (A.d (A.proj (-(n : ℤ)) p)) =
      z (A.proj (-((n+1 : ℕ) : ℤ)) (A.d p))
    have hs : -((n+1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
    have hp := A.proj_d (-((n+1 : ℕ) : ℤ)) p
    rw [hs] at hp
    exact congrArg z hp.symm
  calc
    originalWeightSlice n (E.d (chart.values z)) =
        originalWeightSlice n (chart.values (A.pc.d z)) :=
      congrArg (originalWeightSlice n) (E.d_coeff z).symm
    _ = chart.values (transpose (A.proj (-(n : ℤ))) (A.pc.d z)) :=
      originalWeightSlice_chart E n _
    _ = chart.values (A.pc.d (transpose (A.proj (-((n+1 : ℕ) : ℤ))) z)) :=
      congrArg chart.values h
    _ = E.d (chart.values (transpose (A.proj (-((n+1 : ℕ) : ℤ))) z)) := E.d_coeff _
    _ = E.d (originalWeightSlice (n+1) (chart.values z)) :=
      congrArg E.d (originalWeightSlice_chart E (n+1) z).symm

#print axioms originalWeightSlice_chart
#print axioms originalDifferential_same_output_degree
end HigherReconstruction.PCDual.GZ.Literal
end
