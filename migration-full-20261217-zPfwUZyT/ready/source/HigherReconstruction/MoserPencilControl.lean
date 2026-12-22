import HigherReconstruction.MoserPencil

namespace HigherReconstruction.Moser.Pencil

open Matrix
open scoped Matrix

abbrev UnitMatrix := Matrix (Fin 1) (Fin 1) ℚ

theorem midpoint_zero :
    atParam (affine (1 : UnitMatrix) (-1)) (1/2 : ℚ) = 0 := by
  rw [affine_at]
  ext x y
  fin_cases x
  fin_cases y
  norm_num [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply]

/-- Both end-point maps can be surjective without all intermediate ones
being surjective. This tests why one must remove an exceptional set. -/
theorem endpoints_not_midpoint :
    Function.Surjective (fun x : Fin 1 → ℚ => atParam (affine (1 : UnitMatrix) (-1)) 0 *ᵥ x) ∧
      Function.Surjective (fun x : Fin 1 → ℚ => atParam (affine (1 : UnitMatrix) (-1)) 1 *ᵥ x) ∧
      ¬ Function.Surjective
        (fun x : Fin 1 → ℚ => atParam (affine (1 : UnitMatrix) (-1)) (1/2) *ᵥ x) := by
  rw [midpoint_zero, (affine_endpoints (1 : UnitMatrix) (-1)).1,
    (affine_endpoints (1 : UnitMatrix) (-1)).2]
  refine ⟨surj_of_rightInverse (B := (1 : UnitMatrix)) (by simp),
    surj_of_rightInverse (B := (-1 : UnitMatrix)) (by simp), ?_⟩
  intro h
  obtain ⟨v, hv⟩ := h (fun _ => 1)
  have hc := congrFun hv (0 : Fin 1)
  simp at hc

#print axioms midpoint_zero
#print axioms endpoints_not_midpoint

end HigherReconstruction.Moser.Pencil
