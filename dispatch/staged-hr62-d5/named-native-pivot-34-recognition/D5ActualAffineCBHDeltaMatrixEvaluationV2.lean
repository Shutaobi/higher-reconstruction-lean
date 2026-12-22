import D5ActualAffineCBHPathPresentation
import D5ActualAffineCBHDeltaMatrixProjectors

/-! All relations of the actual affine path quotient hold in the
same delta model. Its extending scalar has (0,0)-entry the original
scalar, which proves faithfulness on the base alone. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.DeltaMatrices

universe u
variable {R : Type u} [CommRing R] (lam : Option V → R)

def letterValue : Extended.Letter → Mat R
  | .point i => E R i
  | .arrow a => X lam a
  | .out => U R
  | .back => Z lam

def freeEvaluation : Free R →ₐ[R] Mat R := FreeAlgebra.lift R (letterValue lam)

theorem freeEvaluation_vertex (i : Option V) : freeEvaluation lam (pathVertex R i) = E R i :=
  FreeAlgebra.lift_ι_apply (letterValue lam) (.point i)
theorem freeEvaluation_arrow (a : Edge) : freeEvaluation lam (pathArrow R a) = X lam a :=
  FreeAlgebra.lift_ι_apply (letterValue lam) (.arrow a)
theorem freeEvaluation_out : freeEvaluation lam (pathOut R) = U R :=
  FreeAlgebra.lift_ι_apply (letterValue lam) .out
theorem freeEvaluation_back : freeEvaluation lam (pathBack R) = Z lam :=
  FreeAlgebra.lift_ι_apply (letterValue lam) .back

theorem freeEvaluation_respects (htrace : weightedTrace lam = 0) :
    ∀ ⦃x y⦄, Relation lam x y → freeEvaluation lam x = freeEvaluation lam y := by
  intro x y h
  cases h with
  | ortho i j =>
    by_cases hij : i = j
    · simpa only [map_mul, freeEvaluation_vertex, if_pos hij] using ortho R i j
    · simpa only [map_mul, freeEvaluation_vertex, if_neg hij, map_zero] using ortho R i j
  | vertexUnit => simpa only [map_add, map_one, freeEvaluation_vertex] using vertexUnit R
  | source a => simpa only [map_mul, freeEvaluation_vertex, freeEvaluation_arrow] using source lam a
  | target a => simpa only [map_mul, freeEvaluation_vertex, freeEvaluation_arrow] using target lam a
  | sourceOut => simpa only [map_mul, freeEvaluation_vertex, freeEvaluation_out] using (sourceU (R := R))
  | targetOut => simpa only [map_mul, freeEvaluation_vertex, freeEvaluation_out] using (targetU (R := R))
  | sourceBack => simpa only [map_mul, freeEvaluation_vertex, freeEvaluation_back] using sourceZ lam
  | targetBack => simpa only [map_mul, freeEvaluation_vertex, freeEvaluation_back] using targetZ lam
  | extra => simpa only [map_mul, map_smul, freeEvaluation_out, freeEvaluation_back,
      freeEvaluation_vertex] using extra lam
  | first => simpa only [map_mul, map_smul, freeEvaluation_arrow, freeEvaluation_vertex] using first lam
  | second => simpa only [map_mul, map_sub, map_smul, freeEvaluation_arrow, freeEvaluation_back,
      freeEvaluation_out, freeEvaluation_vertex] using second lam
  | fork => simpa only [map_mul, map_add, map_sub, map_smul, freeEvaluation_arrow,
      freeEvaluation_vertex] using fork lam
  | pos => simpa only [map_mul, map_smul, freeEvaluation_arrow, freeEvaluation_vertex] using pos lam
  | neg => simpa only [map_mul, map_smul, freeEvaluation_arrow, freeEvaluation_vertex] using neg lam htrace

def evaluation (htrace : weightedTrace lam = 0) : Pi lam →ₐ[R] Mat R :=
  RingQuot.liftAlgHom R ⟨freeEvaluation lam, freeEvaluation_respects lam htrace⟩

theorem evaluation_vertex (htrace : weightedTrace lam = 0) (i : Option V) :
    evaluation lam htrace (e lam i) = E R i := by
  exact (RingQuot.liftAlgHom_mkAlgHom_apply R (freeEvaluation lam)
    (freeEvaluation_respects lam htrace) (pathVertex R i)).trans (freeEvaluation_vertex lam i)

theorem evaluation_extending_scalar_entry (htrace : weightedTrace lam = 0) (a : R) :
    evaluation lam htrace (algebraMap R (Pi lam) a * e lam none) 0 0 = a := by
  rw [map_mul, (evaluation lam htrace).commutes, evaluation_vertex]
  change (algebraMap R (Mat R) a * Matrix.single 0 0 (1 : R) : Mat R) 0 0 = a
  simp [Matrix.algebraMap_matrix_apply]

theorem extending_scalar_injective (htrace : weightedTrace lam = 0) :
    Function.Injective (fun a : R => algebraMap R (Pi lam) a * e lam none) := by
  intro a b hab
  have h := congrArg (fun x : Pi lam => evaluation lam htrace x 0 0) hab
  simpa only [evaluation_extending_scalar_entry lam htrace] using h

#print axioms freeEvaluation_respects
#print axioms evaluation_vertex
#print axioms evaluation_extending_scalar_entry
#print axioms extending_scalar_injective
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.DeltaMatrices
