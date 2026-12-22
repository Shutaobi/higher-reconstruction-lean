import HigherReconstruction.DiagonalBRTVImageRetract
import HigherReconstruction.DiagonalBRTVLiteralCokerGrSplitZero21
import HigherReconstruction.DiagonalBRTVLiteralParityEvenShift21
import HigherReconstruction.DiagonalBRTVLiteralParityOddShift21
import HigherReconstruction.DiagonalBRTVLiteralSuspendCokerR31

/-! An arbitrary integral graded retraction in the actual literal table
gives an R-linear retraction modulo an actual projective factorization:
onto the very same Coker in even degree and onto the original signed
suspension Coker in odd degree. No new choice of a shift label, cover,
triangle or stable category is made. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
universe u

def literalOriginalCokerStableRetract21 {R : Type u} [CommRing R]
    (U V : Coh R) : Prop :=
  ∃ (i : U.M →ₗ[R] V.M) (p : V.M →ₗ[R] U.M)
    (N : Coh R), Module.Projective R N.M ∧
      ∃ (a : U.M →ₗ[R] N.M) (b : N.M →ₗ[R] U.M),
        p.comp i - LinearMap.id = b.comp a

private theorem literalOriginalCokerStableRetract_target21 {R : Type u} [CommRing R]
    (U V W : Coh R) (e : V.M ≃ₗ[R] W.M)
    (h : literalOriginalCokerStableRetract21 U V) :
    literalOriginalCokerStableRetract21 U W := by
  obtain ⟨i,p,N,hN,a,b,hp⟩ := h
  have he : (p.comp e.symm.toLinearMap).comp (e.toLinearMap.comp i) = p.comp i := by
    apply LinearMap.ext
    intro x
    exact congrArg (fun y : V.M => p y) (e.symm_apply_apply (i x))
  exact ⟨e.toLinearMap.comp i,p.comp e.symm.toLinearMap,N,hN,a,b,
    (congrArg (fun c : U.M →ₗ[R] U.M => c - LinearMap.id) he).trans hp⟩

variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F} {n : ℤ}
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
private abbrev literalGrSplitParityTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => literalGrSplitParityTable21 F

theorem literalGrSplit_actualParityShiftCokerRetract21
    (hnz : Function.Injective (fun a : P k I => F*a))
    (h : (ℒ).GrSplit Q T n) :
    literalOriginalCokerStableRetract21 (s.entryCok Q.down)
      (if n%2=0 then s.entryCok T.down else s.literalShiftCokCoh31 T.down) := by
  by_cases hn : n%2=0
  · rw [if_pos hn]
    have hs : (ℒ).Shift T T n :=
      Z2.literalSameLabelEvenShift21 (algebraMap k (P k I)) T n hn
    have h₀ : (ℒ).GrSplit Q T 0 :=
      (Table.GrSplit.zero (ℒ) Q T).mpr (Table.GrSplit.of_shift h hs)
    exact (s.literalGrSplit_zero_iff_actualCokerRetract21 (Q:=Q) (T:=T) hnz).mp h₀
  · rw [if_neg hn]
    have hp : n%2=1 := by omega
    rcases T with ⟨B⟩
    let Y : Z2.Label F := ULift.up (Z2.Factor.literalSuspendFactor31 B)
    have hs : (ℒ).Shift Y (ULift.up B) n :=
      Z2.literalSameSignedSuspensionOddShift21 (algebraMap k (P k I)) B n hp
    have h₀ : (ℒ).GrSplit Q Y 0 :=
      (Table.GrSplit.zero (ℒ) Q Y).mpr (Table.GrSplit.of_shift h hs)
    have hR : literalOriginalCokerStableRetract21 (s.entryCok Q.down) (s.entryCok Y.down) :=
      (s.literalGrSplit_zero_iff_actualCokerRetract21 (Q:=Q) (T:=Y) hnz).mp h₀
    exact literalOriginalCokerStableRetract_target21 (s.entryCok Q.down)
      (s.entryCok Y.down) (s.literalShiftCokCoh31 B) (s.literalSuspendCokerR31 B) hR

#print axioms literalOriginalCokerStableRetract_target21
#print axioms literalGrSplit_actualParityShiftCokerRetract21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
