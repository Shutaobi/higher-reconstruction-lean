import HigherReconstruction.PaperJoins.Sec031ActualOmegaOneSameSignedBinaryOldPolynomialBracket

noncomputable section
namespace HigherReconstruction.HRForms
open scoped TensorProduct
open HigherReconstruction.OddRoof.CompletedInterval
variable (k : Type) [Field k] [CharZero k]

private theorem intervalAmbientReadFormRejoin31 (z : Forms k 1) :
    intervalPoly31 k (intervalAmbientZeroRead31 k z) +
      intervalPoly31 k (intervalAmbientOneRead31 k z) * intervalDt31 k = z := by
  obtain ⟨p,q,rfl⟩ := intervalNormal31 k z
  have h : intervalRead31 k (intervalPoly31 k p + intervalPoly31 k q * intervalDt31 k) =
      TrivSqZeroExt.inl p + TrivSqZeroExt.inr q := by
    rw [map_add,intervalRead_poly31,intervalRead_odd31]
  change intervalPoly31 k (intervalRead31 k _).fst +
      intervalPoly31 k (intervalRead31 k _).snd * intervalDt31 k = _
  rw [h]
  simp

variable {V U : Type} [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

def intervalAmbientOddWriteLinear31 : Polynomial k →ₗ[k] Forms k 1 :=
  ((LinearMap.mul k (Forms k 1)).flip (intervalDt31 k)).comp (intervalPoly31 k).toLinearMap

/-- The two honest polynomial readings jointly detect every finite tensor
with the actual Ω¹, without any chosen basis or projective-limit assumption. -/
theorem intervalAmbientTensorRejoin31 (z : V ⊗[k] Forms k 1) :
    (intervalPoly31 k).toLinearMap.lTensor V ((intervalAmbientZeroRead31 k).lTensor V z) +
      (intervalAmbientOddWriteLinear31 k).lTensor V ((intervalAmbientOneRead31 k).lTensor V z) = z := by
  induction z with
  | zero => simp
  | tmul v a =>
    rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,
        LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,←TensorProduct.tmul_add]
    exact congrArg (fun t : Forms k 1 => v ⊗ₜ[k] t) (intervalAmbientReadFormRejoin31 k a)
  | add a b ha hb =>
    simp only [map_add]
    calc
      _ = ((intervalPoly31 k).toLinearMap.lTensor V ((intervalAmbientZeroRead31 k).lTensor V a) +
          (intervalAmbientOddWriteLinear31 k).lTensor V ((intervalAmbientOneRead31 k).lTensor V a)) +
        ((intervalPoly31 k).toLinearMap.lTensor V ((intervalAmbientZeroRead31 k).lTensor V b) +
          (intervalAmbientOddWriteLinear31 k).lTensor V ((intervalAmbientOneRead31 k).lTensor V b)) := by abel
      _ = _ := by rw [ha,hb]

theorem intervalAmbientTensorZeroIff31 (z : V ⊗[k] Forms k 1) :
    z = 0 ↔ (intervalAmbientZeroRead31 k).lTensor V z = 0 ∧
      (intervalAmbientOneRead31 k).lTensor V z = 0 := by
  constructor
  · intro h
    rw [h,map_zero,map_zero]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,g⟩
    have e := intervalAmbientTensorRejoin31 k z
    rw [h,g,map_zero,map_zero,add_zero] at e
    exact e.symm

def intervalEmbedPiece31 (p : ℤ) : (V ⊗[k] ↥(piece k 1 p)) →ₗ[k] V ⊗[k] Forms k 1 :=
  (piece k 1 p).subtype.lTensor V

/- General finite-window horizontal operation commutes with actual form
coefficient reading; old d lives on the same original first tensor factor. -/
omit [CharZero k] in
theorem intervalHorizontalRead31 {p : ℤ} (D : V →ₗ[k] U)
    (R : Forms k 1 →ₗ[k] Polynomial k) (L : piece k 1 p →ₗ[k] Polynomial k)
    (law : ∀ a : piece k 1 p, R a.val = L a)
    (x : V ⊗[k] ↥(piece k 1 p)) :
    R.lTensor U (D.rTensor (Forms k 1) (intervalEmbedPiece31 k p x)) =
      D.rTensor (Polynomial k) (L.lTensor V x) := by
  induction x with
  | zero => simp
  | tmul v a =>
    simp [intervalEmbedPiece31,law]
  | add a b ha hb => simp only [map_add,ha,hb]

theorem intervalHorizontal00Read31 (D : V →ₗ[k] U)
    (x : V ⊗[k] ↥(piece k 1 0)) :
    (intervalAmbientZeroRead31 k).lTensor U
      (D.rTensor (Forms k 1) (intervalEmbedPiece31 k 0 x)) =
      D.rTensor (Polynomial k) ((intervalZeroEquiv31 k).toLinearMap.lTensor V x) := by
  exact intervalHorizontalRead31 k D (intervalAmbientZeroRead31 k)
    (intervalZeroEquiv31 k).toLinearMap (fun _ => rfl) x

omit [CharZero k] in
theorem intervalHorizontal01Zero31 (D : V →ₗ[k] U)
    (x : V ⊗[k] ↥(piece k 1 0)) :
    (intervalAmbientOneRead31 k).lTensor U
      (D.rTensor (Forms k 1) (intervalEmbedPiece31 k 0 x)) = 0 := by
  simpa using intervalHorizontalRead31 k D (intervalAmbientOneRead31 k)
    (0 : piece k 1 0 →ₗ[k] Polynomial k)
    (fun a => (intervalRead_hom31 k a.property).2 (by decide)) x

theorem intervalHorizontal11Read31 (D : V →ₗ[k] U)
    (x : V ⊗[k] ↥(piece k 1 1)) :
    (intervalAmbientOneRead31 k).lTensor U
      (D.rTensor (Forms k 1) (intervalEmbedPiece31 k 1 x)) =
      D.rTensor (Polynomial k) ((intervalOneEquiv31 k).toLinearMap.lTensor V x) := by
  exact intervalHorizontalRead31 k D (intervalAmbientOneRead31 k)
    (intervalOneEquiv31 k).toLinearMap (fun _ => rfl) x

omit [CharZero k] in
theorem intervalHorizontal10Zero31 (D : V →ₗ[k] U)
    (x : V ⊗[k] ↥(piece k 1 1)) :
    (intervalAmbientZeroRead31 k).lTensor U
      (D.rTensor (Forms k 1) (intervalEmbedPiece31 k 1 x)) = 0 := by
  simpa using intervalHorizontalRead31 k D (intervalAmbientZeroRead31 k)
    (0 : piece k 1 1 →ₗ[k] Polynomial k)
    (fun a => (intervalRead_hom31 k a.property).1 (by decide)) x

omit [CharZero k] in
theorem intervalActualVerticalZeroRead31 {p : ℤ} (x : V ⊗[k] ↥(piece k 1 p)) :
    (intervalAmbientZeroRead31 k).lTensor V
      ((d k 1).lTensor V (intervalEmbedPiece31 k p x)) = 0 := by
  induction x with
  | zero => simp
  | tmul v a =>
    simp only [intervalEmbedPiece31,LinearMap.lTensor_tmul]
    change v ⊗ₜ[k] (intervalRead31 k (d k 1 a.val)).fst = 0
    rw [intervalReadDifferential31,TrivSqZeroExt.fst_inr,TensorProduct.tmul_zero]
  | add a b ha hb => simp only [map_add,ha,hb,add_zero]

theorem intervalActualVerticalOneRead31 (x : V ⊗[k] ↥(piece k 1 0)) :
    (intervalAmbientOneRead31 k).lTensor V
      ((d k 1).lTensor V (intervalEmbedPiece31 k 0 x)) =
      Polynomial.derivative.lTensor V ((intervalZeroEquiv31 k).toLinearMap.lTensor V x) := by
  induction x with
  | zero => simp
  | tmul v a =>
    simp only [intervalEmbedPiece31,LinearMap.lTensor_tmul]
    change v ⊗ₜ[k] (intervalRead31 k (d k 1 a.val)).snd =
      v ⊗ₜ[k] Polynomial.derivative (intervalRead31 k a.val).fst
    rw [intervalReadDifferential31,TrivSqZeroExt.snd_inr]
  | add a b ha hb => simp only [map_add,ha,hb]

theorem intervalActualVerticalOddZero31 (x : V ⊗[k] ↥(piece k 1 1)) :
    (d k 1).lTensor V (intervalEmbedPiece31 k 1 x) = 0 := by
  apply (intervalAmbientTensorZeroIff31 k _).mpr
  refine ⟨intervalActualVerticalZeroRead31 k x,?_⟩
  induction x with
  | zero => simp
  | tmul v a =>
    simp only [intervalEmbedPiece31,LinearMap.lTensor_tmul]
    change v ⊗ₜ[k] (intervalRead31 k (d k 1 a.val)).snd = 0
    rw [intervalReadDifferential31,(intervalRead_hom31 k a.property).1 (by decide)]
    simp
  | add a b ha hb => simp only [map_add,ha,hb,add_zero]

#print axioms intervalAmbientTensorZeroIff31
#print axioms intervalHorizontalRead31
#print axioms intervalActualVerticalZeroRead31
#print axioms intervalActualVerticalOneRead31
#print axioms intervalActualVerticalOddZero31
end HigherReconstruction.HRForms
end
