import HigherReconstruction.GZSandwichBoundaryWord

/-! A length-one ordinary letter in the actual completed Ginzburg
alphabet, with its two original exterior vertex actions. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

/-- This is length one and cohomological degree zero. In this alphabet
the reverse letter has degree −1, and the time loop degree −2 (the
negative of the natural weights in GZ.degrees). -/
def nativeOriginalLengthOne (j : J) :
    Dual k (Test k I (Letter I J) (PCDual.GZ.gamma q)) :=
  chart.values.symm (atom (q:=PCDual.GZ.gamma q) (q.src j) [PCDual.GZ.original j])

theorem nativeOriginalLengthOne_coeffs (j : J) :
    chart.values (nativeOriginalLengthOne (k:=k) q j) =
      single (q:=q) (q.src j) [PCDual.GZ.original j] := by
  change chart.values (chart.values.symm _) = _
  calc
    _ = atom (k:=k) (q:=PCDual.GZ.gamma q) (q.src j) [PCDual.GZ.original j] :=
      LinearEquiv.apply_symm_apply (chart (k:=k) (q:=PCDual.GZ.gamma q)).values
        (atom (k:=k) (q:=PCDual.GZ.gamma q) (q.src j) [PCDual.GZ.original j])
    _ = _ := by
      funext p
      unfold atom single
      by_cases h : p.start = q.src j ∧ p.arrows = [PCDual.GZ.original j] <;> simp [h]

theorem nativeOriginalLengthOne_left (j : J) :
    convolution (vertex (q:=PCDual.GZ.gamma q) (q.src j))
      (nativeOriginalLengthOne (k:=k) q j) = nativeOriginalLengthOne q j := by
  apply (chart (k:=k) (q:=PCDual.GZ.gamma q)).values.injective
  rw [CoefficientDifferential.coeff_mul]
  simp only [nativeOriginalLengthOne, vertex, LinearEquiv.apply_symm_apply]
  change prod (atom (q:=PCDual.GZ.gamma q) (q.src j) [])
      (atom (q.src j) [PCDual.GZ.original j]) = atom (q.src j) [PCDual.GZ.original j]
  have h : (PCDual.GZ.gamma q).Composable (q.src j) [PCDual.GZ.original j] := ⟨rfl,trivial⟩
  exact atom_append (q:=PCDual.GZ.gamma q) (q.src j) [] [PCDual.GZ.original j] h

theorem nativeOriginalLengthOne_right (j : J) :
    convolution (nativeOriginalLengthOne (k:=k) q j)
      (vertex (q:=PCDual.GZ.gamma q) (q.dst j)) = nativeOriginalLengthOne q j := by
  apply (chart (k:=k) (q:=PCDual.GZ.gamma q)).values.injective
  rw [CoefficientDifferential.coeff_mul]
  simp only [nativeOriginalLengthOne, vertex, LinearEquiv.apply_symm_apply]
  change prod (atom (q:=PCDual.GZ.gamma q) (q.src j) [PCDual.GZ.original j])
      (atom (q.dst j) []) = atom (q.src j) [PCDual.GZ.original j]
  have h : (PCDual.GZ.gamma q).Composable (q.src j) ([PCDual.GZ.original j] ++ []) := ⟨rfl,trivial⟩
  exact atom_append (q:=PCDual.GZ.gamma q) (q.src j) [PCDual.GZ.original j] [] h

#print axioms nativeOriginalLengthOne_coeffs
#print axioms nativeOriginalLengthOne_left
#print axioms nativeOriginalLengthOne_right
end HigherReconstruction.PCDual.GZ.Literal
end
