import HigherReconstruction.HRFormsPointSeries

noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W r m n l f : ℕ}

variable (T : Series P W)

theorem pointTerm_image (f : ℕ) (x : TotalZero k I W n) (m j : ℕ) :
    (pointTerm T f x j).val m ∈
      LinearMap.range ((piece k n f).subtype.lTensor (towerOut P W (-(f:ℤ)) m)) := by
  change HRForms.project (U:=Forms k n) (towerOut P W (-(f:ℤ))) (downOut P W (-(f:ℤ))) m
      (pointTerm T f x j) ∈ _
  rw [pointTerm,map_smul]
  apply Submodule.smul_mem
  apply alignOut_image (gradeZero f j) (rfl : (f:ℤ) = f)
  let t := fun _ : Fin (j+1) => (0:ℤ)
  obtain ⟨z,hz,_⟩ := total_degree T t (Nat.succ_pos j) f (n:=n) (fun _ => x)
  exact ⟨z.val m,congrArg (fun v : OutDegree P W ((∑ i, t i)-f) n => v.val m) hz⟩

theorem pointForm_degree (f : ℕ) (x : TotalZero k I W n) :
    ∃! y : (arrays P W (-(f:ℤ))).Limit (piece k n f),
      changeForm (towerOut P W (-(f:ℤ))) (downOut P W (-(f:ℤ))) (piece k n f).subtype y =
        pointForm T f x := by
  apply (arrays P W (-(f:ℤ))).in_piece
  intro m
  rw [pointForm,Tower.sumCuts_at]
  exact Submodule.sum_mem _ fun j _ => pointTerm_image T f x m j

#print axioms pointTerm_image
#print axioms pointForm_degree
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
