import HigherReconstruction.PaperJoins.Sec031ActualOmegaOneGradedPolynomialPiecesFaces
import HigherReconstruction.OddRoofDRCompleted

/-! Read the *actual* barycentric derivative under the original polynomial-interval
presentation. The t=0 face is vertex 1 and t=1 face is vertex 0. These tensor
identities operate on all actual truncated coefficient spaces, not only pure samples. -/
noncomputable section
namespace HigherReconstruction.HRForms
open scoped TensorProduct RightActions
open HigherReconstruction.OddRoof.CompletedInterval
variable (k : Type) [Field k] [CharZero k]

omit [CharZero k] in
/-- In degree zero the form parity operator is literally unchanged. This also
holds after projection to the polynomial part of an arbitrary inhomogeneous form. -/
theorem intervalParityReadFirst31 (z : Forms k 1) :
    (intervalRead31 k (parity k 1 z)).fst = (intervalRead31 k z).fst := by
  refine generate (P:=fun z => (intervalRead31 k (parity k 1 z)).fst =
      (intervalRead31 k z).fst) ?_ ?_ ?_ ?_ z
  · intro c
    rw [parity_c]
  · intro i b
    fin_cases i <;> cases b <;>
      simp [intervalRead_x31,intervalValues31]
  · intro a b ha hb
    simp only [parity_mul,map_mul,TrivSqZeroExt.fst_mul,ha,hb]
  · intro a b ha hb
    simp only [map_add,TrivSqZeroExt.fst_add,ha,hb]

omit [CharZero k] in
private theorem intervalDualSplit31 (a : IntervalDual31 k) :
    TrivSqZeroExt.inl a.fst + TrivSqZeroExt.inr a.snd = a := by
  apply TrivSqZeroExt.ext <;> simp

omit [CharZero k] in
private theorem intervalDualTimesInr31 (a : IntervalDual31 k) (q : Polynomial k) :
    a * TrivSqZeroExt.inr q = TrivSqZeroExt.inr (a.fst*q) := by
  calc
    _ = (TrivSqZeroExt.inl a.fst + TrivSqZeroExt.inr a.snd) *
        TrivSqZeroExt.inr q := congrArg (fun a : IntervalDual31 k => a * TrivSqZeroExt.inr q)
          (intervalDualSplit31 k a).symm
    _ = _ := by simp [add_mul,TrivSqZeroExt.inl_mul_inr,TrivSqZeroExt.inr_mul_inr,smul_eq_mul]

omit [CharZero k] in
private theorem intervalDualInrTimes31 (q : Polynomial k) (a : IntervalDual31 k) :
    TrivSqZeroExt.inr q * a = TrivSqZeroExt.inr (q*a.fst) := by
  rw [mul_comm,intervalDualTimesInr31,mul_comm]

omit [CharZero k] in
/-- The actual differential read on arbitrary (possibly inhomogeneous)
forms is f(t)+g(t)dt ↦ f′(t)dt. This is checked on the original RingQuot
generators, then extended by the actual signed derivation, not by an assumed
compatibility of an independently defined interval model. -/
theorem intervalReadDifferential31 (z : Forms k 1) :
    intervalRead31 k (d k 1 z) =
      TrivSqZeroExt.inr (Polynomial.derivative (intervalRead31 k z).fst) := by
  refine generate (P:=fun z => intervalRead31 k (d k 1 z) =
      TrivSqZeroExt.inr (Polynomial.derivative (intervalRead31 k z).fst)) ?_ ?_ ?_ ?_ z
  · intro c
    rw [d_c,map_zero,(intervalRead31 k).commutes,TrivSqZeroExt.algebraMap_eq_inl']
    simp
  · intro i b
    fin_cases i <;> cases b <;>
      simp [intervalRead_x31,intervalValues31]
  · intro a b ha hb
    rw [d_mul,map_add,map_mul,map_mul,ha,hb,intervalDualInrTimes31,intervalDualTimesInr31,
      intervalParityReadFirst31]
    rw [map_mul,TrivSqZeroExt.fst_mul,Polynomial.derivative_mul]
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_inr,zero_add]
    · simp only [TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_inr]
  · intro a b ha hb
    rw [map_add,map_add,ha,hb,map_add,TrivSqZeroExt.fst_add,Polynomial.derivative_add]
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_inr,zero_add]
    · simp only [TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_inr]

theorem intervalDiffZeroRead31 (z : piece k 1 0) :
    intervalOneEquiv31 k (diffPiece k 1 0 z) =
      Polynomial.derivative (intervalZeroEquiv31 k z) := by
  change (intervalRead31 k (d k 1 z.val)).snd =
    Polynomial.derivative (intervalRead31 k z.val).fst
  rw [intervalReadDifferential31,TrivSqZeroExt.snd_inr]

theorem intervalDiffOneZero31 (z : piece k 1 1) :
    diffPiece k 1 1 z = 0 := by
  apply Subtype.ext
  apply (intervalRead_bijective31 k).injective
  change intervalRead31 k (d k 1 z.val) = intervalRead31 k 0
  rw [intervalReadDifferential31,(intervalRead_hom31 k z.property).1 (by decide)]
  simp

theorem intervalHigherPieceZero31 (e : ℤ) (h0 : e ≠ 0) (h1 : e ≠ 1)
    (z : piece k 1 e) : z = 0 := by
  apply Subtype.ext
  apply (intervalRead_bijective31 k).injective
  apply TrivSqZeroExt.ext
  · change (intervalRead31 k z.val).fst = (intervalRead31 k (0 : Forms k 1)).fst
    rw [map_zero,TrivSqZeroExt.fst_zero]
    exact (intervalRead_hom31 k z.property).1 h0
  · change (intervalRead31 k z.val).snd = (intervalRead31 k (0 : Forms k 1)).snd
    rw [map_zero,TrivSqZeroExt.snd_zero]
    exact (intervalRead_hom31 k z.property).2 h1

variable {V : Type} [AddCommGroup V] [Module k V]

/-- The actual finite cut, after tensoring with Ω¹, has the same derivative
as the polynomial tensor used by the old DR.CompletedInterval. -/
theorem intervalTensorDifferentialRead31 (z : V ⊗[k] ↥(piece k 1 0)) :
    ((intervalOneEquiv31 k).toLinearMap.lTensor V) ((diffPiece k 1 0).lTensor V z) =
      Polynomial.derivative.lTensor V (((intervalZeroEquiv31 k).toLinearMap.lTensor V) z) := by
  induction z with
  | zero => simp
  | tmul v f =>
    rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,LinearMap.lTensor_tmul]
    exact congrArg (fun p : Polynomial k => v ⊗ₜ[k] p) (intervalDiffZeroRead31 k f)
  | add z w hz hw => simp only [map_add,hz,hw]

theorem intervalTensorDifferentialCoeff31 (z : V ⊗[k] ↥(piece k 1 0)) (r : ℕ) :
    expand k V (((intervalOneEquiv31 k).toLinearMap.lTensor V) ((diffPiece k 1 0).lTensor V z)) r =
      ((r:k)+1) • expand k V (((intervalZeroEquiv31 k).toLinearMap.lTensor V) z) (r+1) := by
  rw [intervalTensorDifferentialRead31,derivative]

def intervalFaceLinear31 (u : Fin 2) (p : ℤ) : piece k 1 p →ₗ[k] k :=
  (atVertex k u).toLinearMap.comp (piece k 1 p).subtype

theorem intervalTensorFaceZeroRead31 (u : Fin 2) (z : V ⊗[k] ↥(piece k 1 0)) :
    TensorProduct.rid k V ((intervalFaceLinear31 k u 0).lTensor V z) =
      ev (if u=0 then (1:k) else 0) (((intervalZeroEquiv31 k).toLinearMap.lTensor V) z) := by
  induction z with
  | zero => simp
  | tmul v f =>
    rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,ev_pure]
    simp [intervalFaceLinear31,intervalFaceZeroRead31,Polynomial.aeval_def]
  | add z w hz hw => simp only [map_add,hz,hw]

omit [CharZero k] in
theorem intervalTensorFaceOneZero31 (u : Fin 2) (z : V ⊗[k] ↥(piece k 1 1)) :
    TensorProduct.rid k V ((intervalFaceLinear31 k u 1).lTensor V z) = 0 := by
  induction z with
  | zero => simp
  | tmul v f =>
    rw [LinearMap.lTensor_tmul]
    simp [intervalFaceLinear31,intervalFaceOneRead31]
  | add z w hz hw => simp only [map_add,hz,hw,add_zero]

#print axioms intervalReadDifferential31
#print axioms intervalDiffZeroRead31
#print axioms intervalDiffOneZero31
#print axioms intervalHigherPieceZero31
#print axioms intervalTensorDifferentialRead31
#print axioms intervalTensorDifferentialCoeff31
#print axioms intervalTensorFaceZeroRead31
#print axioms intervalTensorFaceOneZero31
end HigherReconstruction.HRForms
end
