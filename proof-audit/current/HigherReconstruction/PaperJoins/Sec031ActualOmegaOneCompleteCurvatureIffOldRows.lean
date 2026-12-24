import HigherReconstruction.PaperJoins.Sec031ActualNativeOpsCurvatureOnOmegaOneTwoWindowRows
import HigherReconstruction.PaperJoins.Sec031ActualOmegaOneCompatibleDegreePairNegativeOldDt

noncomputable section
namespace HigherReconstruction.HRForms
open scoped TensorProduct
open HigherReconstruction.OddRoof.CompletedInterval
open HigherReconstruction.OddRoof.DiscChart.Weight
variable {k : Type} [Field k] [CharZero k]

section
variable {A B C : Type} [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]

omit [CharZero k] in
private theorem intervalBinaryOtherReadZero31
    {e f : ℤ} (q : ℤ) (F : A →ₗ[k] B →ₗ[k] C)
    (R : Forms k 1 →ₗ[k] Polynomial k)
    (h : ∀ a : piece k 1 e, ∀ b : piece k 1 f, R (a.val*b.val) = 0)
    (x : A ⊗[k] ↥(piece k 1 e)) (y : B ⊗[k] ↥(piece k 1 f)) :
    R.lTensor C (binary 1 q e f F x y) = 0 := by
  simpa using intervalBinaryTensorTransport31 k q F R
    (0 : piece k 1 e →ₗ[k] Polynomial k) (0 : piece k 1 f →ₗ[k] Polynomial k)
    (fun a b => by simpa using h a b) x y

omit [CharZero k] in
/-- Reversing the two finite input tensors uses the exact flip law of the
underlying bilinear maps and ordinary polynomial commutativity. -/
theorem intervalPolynomialBracketFlip31 (F : A →ₗ[k] B →ₗ[k] C)
    (G : B →ₗ[k] A →ₗ[k] C) (h : ∀ a b, G b a = F a b)
    (x : A ⊗[k] Polynomial k) (y : B ⊗[k] Polynomial k) :
    bracket G y x = bracket F x y := by
  induction x with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | tmul a p =>
    induction y with
    | zero => simp
    | add b c hb hc => simp only [map_add,LinearMap.add_apply,hb,hc]
    | tmul b q => rw [bracket_pure,bracket_pure,h,mul_comm q p]
end

namespace Ops
variable (A : Ops k) (z : A.Zero 1) (m : ℕ)

/-- No new Lie axiom: the eventual specialization supplies the actual
graded skew law on the same original weight windows. The raw shifted
mixed pair is a flip, because it already includes the minus from p=-1. -/
def IntervalMixedFlip31 (A : Ops k) : Prop :=
  ∀ (m : ℕ) (a : (A.D 1).G m) (b : (A.D 0).G m),
    A.B (-1) 0 m b a = A.B 0 (-1) m a b

theorem intervalZeroCurvaturePolyRead31 :
    let gamma := ((intervalPairRead31 A z).1.val m)
    (intervalAmbientZeroRead31 k).lTensor ((A.D 2).G m) ((A.curv z 0).val m) =
      (show (A.D 2).G m ⊗[k] Polynomial k from (A.δ 0 m).rTensor (Polynomial k) gamma) +
        (2:k)⁻¹ • (show (A.D 2).G m ⊗[k] Polynomial k from bracket (A.B 0 0 m) gamma gamma) := by
  dsimp only
  rw [intervalCurvatureZeroAt31, (intervalPairReadCut31 A z m).1]
  dsimp only
  simp only [map_add,map_smul]
  have hH :
      (intervalAmbientZeroRead31 k).lTensor ((A.D 2).G m)
        ((A.δ 0 m).rTensor (Forms k 1) (intervalEmbedPiece31 k 0 ((z 0).val m))) =
      (A.δ 0 m).rTensor (Polynomial k)
        ((intervalZeroEquiv31 k).toLinearMap.lTensor ((A.D 1).G m) ((z 0).val m)) :=
    intervalHorizontal00Read31 k (A.δ 0 m) ((z 0).val m)
  have hB :
      (intervalAmbientZeroRead31 k).lTensor ((A.D 2).G m)
        (binary 1 0 0 0 (A.B 0 0 m) ((z 0).val m) ((z 0).val m)) =
      bracket (A.B 0 0 m)
        ((intervalZeroEquiv31 k).toLinearMap.lTensor ((A.D 1).G m) ((z 0).val m))
        ((intervalZeroEquiv31 k).toLinearMap.lTensor ((A.D 1).G m) ((z 0).val m)) :=
    intervalBinary00Read31 k 0 (A.B 0 0 m) ((z 0).val m) ((z 0).val m)
  rw [hH,hB]

theorem intervalZeroCurvatureOddRead31 :
    (intervalAmbientOneRead31 k).lTensor ((A.D 2).G m) ((A.curv z 0).val m) = 0 := by
  rw [intervalCurvatureZeroAt31]
  dsimp only
  simp only [map_add,map_smul]
  have hH : (intervalAmbientOneRead31 k).lTensor ((A.D 2).G m)
      ((A.δ 0 m).rTensor (Forms k 1) (intervalEmbedPiece31 k 0 ((z 0).val m))) = 0 :=
    intervalHorizontal01Zero31 k (A.δ 0 m) ((z 0).val m)
  have hB : (intervalAmbientOneRead31 k).lTensor ((A.D 2).G m)
      (binary 1 0 0 0 (A.B 0 0 m) ((z 0).val m) ((z 0).val m)) = 0 :=
    intervalBinaryOtherReadZero31 0 (A.B 0 0 m) (intervalAmbientOneRead31 k)
      (fun a b => (intervalReadProduct0031 k a b).2) ((z 0).val m) ((z 0).val m)
  rw [hH,hB,smul_zero,add_zero]

theorem intervalOneCurvatureEvenRead31 :
    (intervalAmbientZeroRead31 k).lTensor ((A.D 1).G m) ((A.curv z 1).val m) = 0 := by
  rw [intervalCurvatureOneAt31]
  dsimp only
  simp only [map_add,map_smul,intervalActualVerticalZeroRead31]
  have hH : (intervalAmbientZeroRead31 k).lTensor ((A.D 1).G m)
      ((A.δ (-1) m).rTensor (Forms k 1) (intervalEmbedPiece31 k 1 ((z 1).val m))) = 0 :=
    intervalHorizontal10Zero31 k (A.δ (-1) m) ((z 1).val m)
  have hB01 : (intervalAmbientZeroRead31 k).lTensor ((A.D 1).G m)
      (binary 1 (-1) 0 1 (A.B 0 (-1) m) ((z 0).val m) ((z 1).val m)) = 0 :=
    intervalBinaryOtherReadZero31 (-1) (A.B 0 (-1) m) (intervalAmbientZeroRead31 k)
      (fun a b => (intervalReadProduct0131 k a b).1) ((z 0).val m) ((z 1).val m)
  have hB10 : (intervalAmbientZeroRead31 k).lTensor ((A.D 1).G m)
      (binary 1 0 1 0 (A.B (-1) 0 m) ((z 1).val m) ((z 0).val m)) = 0 :=
    intervalBinaryOtherReadZero31 0 (A.B (-1) 0 m) (intervalAmbientZeroRead31 k)
      (fun a b => (intervalReadProduct1031 k a b).1) ((z 1).val m) ((z 0).val m)
  rw [hH,hB01,hB10]
  simp only [add_zero,smul_zero]

/-- Before the orientation convention for the old dt variable is
introduced, native curvature reads derivative + d eta + [gamma,eta]. -/
theorem intervalOneCurvatureOddRead31 (flip : A.IntervalMixedFlip31) :
    let gamma := (intervalZeroEquiv31 k).toLinearMap.lTensor ((A.D 1).G m) ((z 0).val m)
    let eta := (intervalOneEquiv31 k).toLinearMap.lTensor ((A.D 0).G m) ((z 1).val m)
    (intervalAmbientOneRead31 k).lTensor ((A.D 1).G m) ((A.curv z 1).val m) =
      (show (A.D 1).G m ⊗[k] Polynomial k from (A.δ (-1) m).rTensor (Polynomial k) eta) +
        Polynomial.derivative.lTensor ((A.D 1).G m) gamma +
        (show (A.D 1).G m ⊗[k] Polynomial k from bracket (A.B 0 (-1) m) gamma eta) := by
  dsimp only
  rw [intervalCurvatureOneAt31]
  dsimp only
  simp only [map_add,map_smul,intervalActualVerticalOneRead31]
  let gamma := (intervalZeroEquiv31 k).toLinearMap.lTensor ((A.D 1).G m) ((z 0).val m)
  let eta := (intervalOneEquiv31 k).toLinearMap.lTensor ((A.D 0).G m) ((z 1).val m)
  have hH :
      (intervalAmbientOneRead31 k).lTensor ((A.D 1).G m)
        ((A.δ (-1) m).rTensor (Forms k 1) (intervalEmbedPiece31 k 1 ((z 1).val m))) =
      (A.δ (-1) m).rTensor (Polynomial k) eta :=
    intervalHorizontal11Read31 k (A.δ (-1) m) ((z 1).val m)
  have hB01 :
      (intervalAmbientOneRead31 k).lTensor ((A.D 1).G m)
        (binary 1 (-1) 0 1 (A.B 0 (-1) m) ((z 0).val m) ((z 1).val m)) =
      bracket (A.B 0 (-1) m) gamma eta :=
    intervalBinary01Read31 k (-1) (A.B 0 (-1) m) ((z 0).val m) ((z 1).val m)
  have hB10 :
      (intervalAmbientOneRead31 k).lTensor ((A.D 1).G m)
        (binary 1 0 1 0 (A.B (-1) 0 m) ((z 1).val m) ((z 0).val m)) =
      (show (A.D 1).G m ⊗[k] Polynomial k from χ k 0 • bracket (A.B (-1) 0 m) eta gamma) :=
    intervalBinary10Read31 k 0 (A.B (-1) 0 m) ((z 1).val m) ((z 0).val m)
  rw [hH,hB01,hB10]
  dsimp only
  rw [show χ k 0 = 1 by simp [χ],one_smul]
  have hflip : bracket (A.B (-1) 0 m) eta gamma = bracket (A.B 0 (-1) m) gamma eta :=
    intervalPolynomialBracketFlip31 (A.B 0 (-1) m) (A.B (-1) 0 m) (flip m) gamma eta
  rw [hflip]
  have halfDouble (a : (A.D 1).G m ⊗[k] Polynomial k) : (2:k)⁻¹ • (a+a) = a := by
    rw [←two_smul k a,smul_smul,inv_mul_cancel₀ (by norm_num : (2:k) ≠ 0),one_smul]
  rw [halfDouble]

/-- Exact curvature equation and evolution in the OLD interval convention.
This is the completed-degree statement at every actual window. No
choice of representative or introduction of a second path is involved. -/
theorem intervalCompleteMCOldRows31 (flip : A.IntervalMixedFlip31) :
    A.MC z ↔ ∀ m : ℕ,
      let gamma := (intervalPairRead31 A z).1.val m
      let xi := (intervalPairRead31 A z).2.val m
      (show (A.D 2).G m ⊗[k] Polynomial k from (A.δ 0 m).rTensor (Polynomial k) gamma) +
        (2:k)⁻¹ • (show (A.D 2).G m ⊗[k] Polynomial k from bracket (A.B 0 0 m) gamma gamma) = 0 ∧
      Polynomial.derivative.lTensor ((A.D 1).G m) gamma =
        (show (A.D 1).G m ⊗[k] Polynomial k from (A.δ (-1) m).rTensor (Polynomial k) xi) +
          (show (A.D 1).G m ⊗[k] Polynomial k from bracket (A.B 0 (-1) m) gamma xi) := by
  rw [A.intervalCompleteMCByTwoCuts31]
  apply forall_congr'
  intro m
  let c0 : (A.D 2).G m ⊗[k] Forms k 1 := (A.curv z 0).val m
  let c1 : (A.D 1).G m ⊗[k] Forms k 1 := (A.curv z 1).val m
  let gamma := (intervalZeroEquiv31 k).toLinearMap.lTensor ((A.D 1).G m) ((z 0).val m)
  let eta := (intervalOneEquiv31 k).toLinearMap.lTensor ((A.D 0).G m) ((z 1).val m)
  let d0 : (A.D 2).G m ⊗[k] Polynomial k := (A.δ 0 m).rTensor (Polynomial k) gamma
  let b00 : (A.D 2).G m ⊗[k] Polynomial k := bracket (A.B 0 0 m) gamma gamma
  let d1 : (A.D 1).G m ⊗[k] Polynomial k := (A.δ (-1) m).rTensor (Polynomial k) eta
  let b01 : (A.D 1).G m ⊗[k] Polynomial k := bracket (A.B 0 (-1) m) gamma eta
  let der : (A.D 1).G m ⊗[k] Polynomial k := Polynomial.derivative.lTensor ((A.D 1).G m) gamma
  have h0 : (intervalAmbientZeroRead31 k).lTensor ((A.D 2).G m) c0 =
      d0 + (2:k)⁻¹ • b00 := A.intervalZeroCurvaturePolyRead31 z m
  have h0' : (intervalAmbientOneRead31 k).lTensor ((A.D 2).G m) c0 = 0 :=
    A.intervalZeroCurvatureOddRead31 z m
  have h1' : (intervalAmbientZeroRead31 k).lTensor ((A.D 1).G m) c1 = 0 :=
    A.intervalOneCurvatureEvenRead31 z m
  have h1 : (intervalAmbientOneRead31 k).lTensor ((A.D 1).G m) c1 =
      d1 + der + b01 := A.intervalOneCurvatureOddRead31 z m flip
  dsimp only
  change c0 = 0 ∧ c1 = 0 ↔ _
  rw [intervalAmbientTensorZeroIff31 k c0,intervalAmbientTensorZeroIff31 k c1,
    h0,h0',h1',h1]
  simp only [eq_self,true_and,and_true]
  rw [(intervalPairReadCut31 A z m).1,(intervalPairReadCut31 A z m).2]
  simp only [map_neg]
  change d0 + (2:k)⁻¹ • b00 = 0 ∧ d1 + der + b01 = 0 ↔
      d0 + (2:k)⁻¹ • b00 = 0 ∧ der = -d1 + -b01
  constructor
  · rintro ⟨hc,he⟩
    refine ⟨hc,sub_eq_zero.mp ?_⟩
    rw [show der - (-d1 + -b01) = d1 + der + b01 by abel,he]
  · rintro ⟨hc,he⟩
    refine ⟨hc,?_⟩
    rw [he]
    abel

#print axioms intervalPolynomialBracketFlip31
#print axioms intervalZeroCurvaturePolyRead31
#print axioms intervalOneCurvatureOddRead31
#print axioms intervalCompleteMCOldRows31
end Ops
end HigherReconstruction.HRForms
end
