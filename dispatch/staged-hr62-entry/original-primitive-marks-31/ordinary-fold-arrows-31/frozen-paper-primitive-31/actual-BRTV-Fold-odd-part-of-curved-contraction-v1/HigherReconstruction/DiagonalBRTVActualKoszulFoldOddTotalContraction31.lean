import HigherReconstruction.DiagonalBRTVNativeKoszulFoldParity31
import Mathlib.Tactic.NoncommRing

/-! Retain the actual odd part of a total contraction. Complementary
Fold projectors make its two cross terms preserve dH+Hd=id. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I} (A : KoszulBounded31 F)

private theorem foldOddPart_product31 {E : Type u} [Ring E] (P Q H : E)
    (hP : P*P=P) (hQ : Q*Q=Q) (hQP : Q*P=0) :
    Q*(P*H*Q+Q*H*P) = (P*H*Q+Q*H*P)*P := by
  calc
    Q*(P*H*Q+Q*H*P) = (Q*P)*H*Q+(Q*Q)*H*P := by noncomm_ring
    _ = Q*H*P := by rw [hQP,hQ,zero_mul,zero_mul,zero_add]
    _ = P*H*(Q*P)+Q*H*(P*P) := by rw [hQP,hP,mul_zero,zero_add]
    _ = (P*H*Q+Q*H*P)*P := by noncomm_ring

def foldTotalOddPart31 (H : Module.End (P k I) (foldTotalCarrier31 A)) :
    Module.End (P k I) (foldTotalCarrier31 A) :=
  foldParityProject31 A 0 * H * foldParityProject31 A 1 +
    foldParityProject31 A 1 * H * foldParityProject31 A 0

theorem foldTotalParity_orthogonal31 :
    foldParityProject31 A 0 * foldParityProject31 A 1 = 0 ∧
      foldParityProject31 A 1 * foldParityProject31 A 0 = 0 := by
  let P := foldParityProject31 A 0
  let Q := foldParityProject31 A 1
  have h : P+Q=1 := foldParityProject_sum31 A
  have hP : P*P=P := foldParityProject_square31 A 0
  have hQ : Q*Q=Q := foldParityProject_square31 A 1
  constructor
  · change P*Q=0
    calc
      P*Q = P*(P+Q)-P*P := by noncomm_ring
      _ = 0 := by rw [h,mul_one,hP,sub_self]
  · change Q*P=0
    calc
      Q*P = Q*(P+Q)-Q*Q := by noncomm_ring
      _ = 0 := by rw [h,mul_one,hQ,sub_self]

theorem foldTotalOddPart_swaps31 (H : Module.End (P k I) (foldTotalCarrier31 A)) :
    foldParityProject31 A 1 * foldTotalOddPart31 A H =
        foldTotalOddPart31 A H * foldParityProject31 A 0 ∧
      foldParityProject31 A 0 * foldTotalOddPart31 A H =
        foldTotalOddPart31 A H * foldParityProject31 A 1 := by
  obtain ⟨hPQ,hQP⟩ := foldTotalParity_orthogonal31 A
  have hP : foldParityProject31 A 0 * foldParityProject31 A 0 = foldParityProject31 A 0 :=
    foldParityProject_square31 A 0
  have hQ : foldParityProject31 A 1 * foldParityProject31 A 1 = foldParityProject31 A 1 :=
    foldParityProject_square31 A 1
  refine ⟨foldOddPart_product31 _ _ H hP hQ hQP,?_⟩
  unfold foldTotalOddPart31
  rw [add_comm]
  exact foldOddPart_product31 _ _ H hQ hP hPQ

theorem foldTotalOddPart_contract31 (H : Module.End (P k I) (foldTotalCarrier31 A))
    (hH : foldTotalCurved31 A * H + H * foldTotalCurved31 A = 1) :
    foldTotalCurved31 A * foldTotalOddPart31 A H + foldTotalOddPart31 A H * foldTotalCurved31 A = 1 := by
  let P := foldParityProject31 A 0
  let Q := foldParityProject31 A 1
  let D := foldTotalCurved31 A
  have h : P+Q=1 := foldParityProject_sum31 A
  have hP : P*P=P := foldParityProject_square31 A 0
  have hQ : Q*Q=Q := foldParityProject_square31 A 1
  have hp : Q*D=D*P := foldParityProject_curved31 A 0 1 (by decide)
  have hq : P*D=D*Q := foldParityProject_curved31 A 1 0 (by decide)
  change D*(P*H*Q+Q*H*P)+(P*H*Q+Q*H*P)*D=1
  calc
    D*(P*H*Q+Q*H*P)+(P*H*Q+Q*H*P)*D =
      (D*P)*H*Q+(D*Q)*H*P+(P*H*(Q*D)+Q*H*(P*D)) := by noncomm_ring
    _ = (Q*D)*H*Q+(P*D)*H*P+(P*H*(D*P)+Q*H*(D*Q)) :=
      congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg (fun x => x*H*Q) hp.symm)
        (congrArg (fun x => x*H*P) hq.symm))
        (congrArg₂ (·+·) (congrArg (fun x => P*H*x) hp) (congrArg (fun x => Q*H*x) hq))
    _ = P*(D*H+H*D)*P+Q*(D*H+H*D)*Q := by noncomm_ring
    _ = 1 := by rw [show D*H+H*D=1 from hH,mul_one,mul_one,hP,hQ,h]

#print axioms foldTotalParity_orthogonal31
#print axioms foldTotalOddPart_swaps31
#print axioms foldTotalOddPart_contract31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
