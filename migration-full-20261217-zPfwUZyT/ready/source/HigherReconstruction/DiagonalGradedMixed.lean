import HigherReconstruction.DiagonalGradedLetters
import HigherReconstruction.DiagonalScalarTarget

/-! # Finite homogeneous expansions in the mixed model; coefficient base change -/
namespace HigherReconstruction.DiagonalWord
noncomputable section
open CompletedDiagonalOperators CompletedDiagonalCliffordMap CompletedDiagonalFormal
open CompletedDiagonalSpecialization CompletedDiagonalSymbol CompletedMixedReduction
open CompletedMixedCoordinates CorrectedCycleLifts CorrectedLiftProduct
open FormalDiagonalHessian FormalSeriesPartial KoszulHessian SpecializedDiagonalWeights
open DiagonalWeights DiagonalEnd
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]

abbrev mixedExt (k I : Type*) [Field k] := Ext (S k I) (MixedVectors k I)
abbrev targetExt (k I : Type*) [Field k] := Ext (Target k I) (TargetVectors k I)

theorem vector_mix (v : MixedVectors k I) :
    Mix (Letter k I) (ExteriorAlgebra.ι (S k I) v) := by
  obtain ⟨x,a⟩ := v
  let p := LinearMap.inl (S k I) (V k I) (D k I)
  let q := LinearMap.inr (S k I) (V k I) (D k I)
  have e : (x,a) = p x + q a := by
    change (x,a) = (x,0) + (0,a)
    simp
  rw [e,map_add]
  apply Mix.add
  · rw [pi_eq_sum_univ' x,map_sum,map_sum]
    apply Mix.sum
    intro i
    rw [map_smul,map_smul]
    exact .smul _ (.pure (.letter (.create i)))
  · have h : row (dualCoordinates a) = a := dualCoordinates.symm_apply_apply a
    rw [← h,row,map_sum,map_sum]
    apply Mix.sum
    intro i
    rw [map_smul,map_smul]
    exact .smul _ (.pure (.letter (.correct i)))

theorem symbol_mix (z : mixedExt k I) : Mix (Letter k I) z :=
  Mix.expand vector_mix z

theorem lift_form {n : ℤ} {z : targetExt k I} (h : Form (Axis k I) n z) :
    Form (Letter k I) n (cLiftExterior z) := by
  refine Form.map sectionMap cVectorLift (fun {m x} hx => DiagonalScalar.lift_degree m x hx) ?_ h
  intro j v hv
  cases hv with
  | coord i => rw [cVectorLift_basis]; exact .letter (.correct i)

theorem project_form {n : ℤ} {z : mixedExt k I} (h : Form (Letter k I) n z) :
    Form (Axis k I) n (cProjectExterior z) := by
  refine Form.map specialize cVectorProject (fun {m x} hx => DiagonalScalar.spec_degree m x hx) ?_ h
  intro j v hv
  cases hv with
  | create i =>
    have e : cVectorProject (k := k) (I := I) (Pi.single i 1,0) = 0 := by
      funext j
      rw [cVectorProject_apply,LinearMap.zero_apply,map_zero]
      rfl
    rw [e,map_zero]
    exact .zero _ _
  | correct i =>
    rw [← cVectorLift_basis,cVector_left_inv]
    exact .letter (.coord i)

#print axioms symbol_mix
#print axioms lift_form
#print axioms project_form
end
end HigherReconstruction.DiagonalWord
