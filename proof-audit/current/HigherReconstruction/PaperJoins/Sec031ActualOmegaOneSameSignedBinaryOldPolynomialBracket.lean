import HigherReconstruction.PaperJoins.Sec031ActualOmegaOneSameDifferentialTensorFacesOldCompletedBasis
import HigherReconstruction.HRFormsBinary

noncomputable section
namespace HigherReconstruction.HRForms
open scoped TensorProduct RightActions
open HigherReconstruction.OddRoof.CompletedInterval
open HigherReconstruction.OddRoof.DiscChart.Weight
variable (k : Type) [Field k] [CharZero k]

def intervalAmbientZeroRead31 : Forms k 1 →ₗ[k] Polynomial k :=
  (TrivSqZeroExt.fstHom k (Polynomial k) (Polynomial k)).toLinearMap.comp
    (intervalRead31 k).toLinearMap

def intervalAmbientOneRead31 : Forms k 1 →ₗ[k] Polynomial k :=
  ((TrivSqZeroExt.sndHom (Polynomial k) (Polynomial k)).restrictScalars k).comp
    (intervalRead31 k).toLinearMap

theorem intervalExactEvenHomogeneousRead31 (a : piece k 1 0) :
    intervalRead31 k a.val = TrivSqZeroExt.inl (intervalZeroEquiv31 k a) := by
  apply TrivSqZeroExt.ext
  · rfl
  · rw [TrivSqZeroExt.snd_inl]
    exact (intervalRead_hom31 k a.property).2 (by decide)

theorem intervalExactOddHomogeneousRead31 (a : piece k 1 1) :
    intervalRead31 k a.val = TrivSqZeroExt.inr (intervalOneEquiv31 k a) := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_inr]
    exact (intervalRead_hom31 k a.property).1 (by decide)
  · rfl

/-- All four products in the exact original form algebra, read in the
old polynomial coefficients. This includes the vanishing of dt², not
a truncation of the mixed bracket. -/
theorem intervalReadProduct0031 (a b : piece k 1 0) :
    intervalAmbientZeroRead31 k (a.val*b.val) =
      intervalZeroEquiv31 k a * intervalZeroEquiv31 k b ∧
    intervalAmbientOneRead31 k (a.val*b.val) = 0 := by
  change (intervalRead31 k (a.val*b.val)).fst = _ ∧
    (intervalRead31 k (a.val*b.val)).snd = 0
  rw [map_mul,intervalExactEvenHomogeneousRead31,intervalExactEvenHomogeneousRead31]
  constructor
  · rw [TrivSqZeroExt.inl_mul_inl,TrivSqZeroExt.fst_inl]
  · rw [TrivSqZeroExt.inl_mul_inl,TrivSqZeroExt.snd_inl]

theorem intervalReadProduct0131 (a : piece k 1 0) (b : piece k 1 1) :
    intervalAmbientZeroRead31 k (a.val*b.val) = 0 ∧
    intervalAmbientOneRead31 k (a.val*b.val) =
      intervalZeroEquiv31 k a * intervalOneEquiv31 k b := by
  change (intervalRead31 k (a.val*b.val)).fst = 0 ∧
    (intervalRead31 k (a.val*b.val)).snd = _
  rw [map_mul,intervalExactEvenHomogeneousRead31,intervalExactOddHomogeneousRead31]
  simp [TrivSqZeroExt.inl_mul_inr,smul_eq_mul]

theorem intervalReadProduct1031 (a : piece k 1 1) (b : piece k 1 0) :
    intervalAmbientZeroRead31 k (a.val*b.val) = 0 ∧
    intervalAmbientOneRead31 k (a.val*b.val) =
      intervalOneEquiv31 k a * intervalZeroEquiv31 k b := by
  change (intervalRead31 k (a.val*b.val)).fst = 0 ∧
    (intervalRead31 k (a.val*b.val)).snd = _
  rw [map_mul,intervalExactOddHomogeneousRead31,intervalExactEvenHomogeneousRead31,mul_comm]
  simp [TrivSqZeroExt.inl_mul_inr,smul_eq_mul,mul_comm]

theorem intervalReadProduct1131 (a b : piece k 1 1) :
    intervalAmbientZeroRead31 k (a.val*b.val) = 0 ∧
    intervalAmbientOneRead31 k (a.val*b.val) = 0 := by
  change (intervalRead31 k (a.val*b.val)).fst = 0 ∧
    (intervalRead31 k (a.val*b.val)).snd = 0
  rw [map_mul,intervalExactOddHomogeneousRead31,intervalExactOddHomogeneousRead31]
  simp [TrivSqZeroExt.inr_mul_inr]

variable {A B C : Type} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]

/- General bilinear transport for the actual signed binary operation.
The old bracket is used on both independent finite coefficient tensors.
The purity rule is only a step in the tensor induction, not a purity assumption. -/
omit [CharZero k] in
theorem intervalBinaryTensorTransport31 {e f : ℤ} (q : ℤ)
    (F : A →ₗ[k] B →ₗ[k] C)
    (R : Forms k 1 →ₗ[k] Polynomial k)
    (L : piece k 1 e →ₗ[k] Polynomial k)
    (M : piece k 1 f →ₗ[k] Polynomial k)
    (law : ∀ a : piece k 1 e, ∀ b : piece k 1 f,
      R (a.val*b.val) = L a * M b)
    (x : A ⊗[k] ↥(piece k 1 e)) (y : B ⊗[k] ↥(piece k 1 f)) :
    R.lTensor C (binary 1 q e f F x y) =
      χ k (e*q) • bracket F (L.lTensor A x) (M.lTensor B y) := by
  induction x with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb,smul_add]
  | tmul a u =>
    induction y with
    | zero => simp
    | add c d hc hd => simp only [map_add,hc,hd,smul_add]
    | tmul b v =>
      rw [binary_pure,map_smul,LinearMap.lTensor_tmul,law,
        LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,bracket_pure]

/-- The actual 0-form / 0-form product reads the old polynomial bracket. -/
theorem intervalBinary00Read31 (q : ℤ) (F : A →ₗ[k] B →ₗ[k] C)
    (x : A ⊗[k] ↥(piece k 1 0)) (y : B ⊗[k] ↥(piece k 1 0)) :
    (intervalAmbientZeroRead31 k).lTensor C (binary 1 q 0 0 F x y) =
      bracket F ((intervalZeroEquiv31 k).toLinearMap.lTensor A x)
        ((intervalZeroEquiv31 k).toLinearMap.lTensor B y) := by
  simpa [χ] using intervalBinaryTensorTransport31 k q F (intervalAmbientZeroRead31 k)
    (intervalZeroEquiv31 k).toLinearMap (intervalZeroEquiv31 k).toLinearMap
    (fun a b => (intervalReadProduct0031 k a b).1) x y

theorem intervalBinary01Read31 (q : ℤ) (F : A →ₗ[k] B →ₗ[k] C)
    (x : A ⊗[k] ↥(piece k 1 0)) (y : B ⊗[k] ↥(piece k 1 1)) :
    (intervalAmbientOneRead31 k).lTensor C (binary 1 q 0 1 F x y) =
      bracket F ((intervalZeroEquiv31 k).toLinearMap.lTensor A x)
        ((intervalOneEquiv31 k).toLinearMap.lTensor B y) := by
  simpa [χ] using intervalBinaryTensorTransport31 k q F (intervalAmbientOneRead31 k)
    (intervalZeroEquiv31 k).toLinearMap (intervalOneEquiv31 k).toLinearMap
    (fun a b => (intervalReadProduct0131 k a b).2) x y

theorem intervalBinary10Read31 (q : ℤ) (F : A →ₗ[k] B →ₗ[k] C)
    (x : A ⊗[k] ↥(piece k 1 1)) (y : B ⊗[k] ↥(piece k 1 0)) :
    (intervalAmbientOneRead31 k).lTensor C (binary 1 q 1 0 F x y) =
      χ k q • bracket F ((intervalOneEquiv31 k).toLinearMap.lTensor A x)
        ((intervalZeroEquiv31 k).toLinearMap.lTensor B y) := by
  simpa only [one_mul] using intervalBinaryTensorTransport31 k q F (intervalAmbientOneRead31 k)
    (intervalOneEquiv31 k).toLinearMap (intervalZeroEquiv31 k).toLinearMap
    (fun a b => (intervalReadProduct1031 k a b).2) x y

/-- Neither of the two degree-one factors can leave behind a spurious
two-form in the actual interval algebra. -/
theorem intervalBinary11ReadZero31 (q : ℤ) (F : A →ₗ[k] B →ₗ[k] C)
    (x : A ⊗[k] ↥(piece k 1 1)) (y : B ⊗[k] ↥(piece k 1 1)) :
    (intervalAmbientZeroRead31 k).lTensor C (binary 1 q 1 1 F x y) = 0 ∧
      (intervalAmbientOneRead31 k).lTensor C (binary 1 q 1 1 F x y) = 0 := by
  constructor
  · simpa using intervalBinaryTensorTransport31 k q F (intervalAmbientZeroRead31 k)
      (0 : piece k 1 1 →ₗ[k] Polynomial k) (0 : piece k 1 1 →ₗ[k] Polynomial k)
      (fun a b => by simpa using (intervalReadProduct1131 k a b).1) x y
  · simpa using intervalBinaryTensorTransport31 k q F (intervalAmbientOneRead31 k)
      (0 : piece k 1 1 →ₗ[k] Polynomial k) (0 : piece k 1 1 →ₗ[k] Polynomial k)
      (fun a b => by simpa using (intervalReadProduct1131 k a b).2) x y

#print axioms intervalReadProduct0031
#print axioms intervalReadProduct0131
#print axioms intervalReadProduct1031
#print axioms intervalReadProduct1131
#print axioms intervalBinaryTensorTransport31
#print axioms intervalBinary00Read31
#print axioms intervalBinary01Read31
#print axioms intervalBinary10Read31
#print axioms intervalBinary11ReadZero31
end HigherReconstruction.HRForms
end
