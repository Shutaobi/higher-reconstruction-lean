import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedRaw31

/-! The original strict K identity folds to the identity matrix on the
same finite parity bases. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

open CategoryTheory

omit [Fintype I] in
theorem foldTotalHom_id31 (A : KoszulBounded31 F) :
    foldTotalHom31 (idHom A.base) = LinearMap.id :=
  (foldTotalHom_strictZero31 (𝟙 A)).trans (foldTotalMap_id31 A)

omit [Fintype I] in
theorem foldParityRangeHom_id31 (A : KoszulBounded31 F) (p : ℤ) :
    foldParityRangeHom31 (idHom A.base) p p (by rw [add_zero]) = LinearMap.id :=
  LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (foldTotalHom_id31 A) x.val)

theorem foldFramedBlock_id31 (A : KoszulBounded31 F)
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i)) (p : ℤ) :
    foldFramedBlock31 hA hA (idHom A.base) p p (by rw [add_zero]) = 1 := by
  unfold foldFramedBlock31
  rw [foldParityRangeHom_id31, LinearMap.toMatrix_id]

open scoped Classical in
theorem foldFramedRaw_id31 (A : KoszulBounded31 F)
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i)) :
    foldFramedRaw31 hA hA (idHom A.base) = 1 := by
  rw [foldFramedRaw_even31 hA hA (idHom A.base) (by decide), foldFramedBlock_id31,
    foldFramedBlock_id31]
  apply Matrix.ext
  intro i j
  rcases i with (i|i) <;> rcases j with (j|j)
  · by_cases h : i=j <;> simp [Matrix.one_apply,h]
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply]
  · by_cases h : i=j <;> simp [Matrix.one_apply,h]

#print axioms foldTotalHom_id31
#print axioms foldParityRangeHom_id31
#print axioms foldFramedBlock_id31
#print axioms foldFramedRaw_id31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
