import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiteralPointFoldLiftMatch31
import HigherReconstruction.DiagonalTargetCreation
import HigherReconstruction.DiagonalBRTVCoordinates

/-! On the already fixed printed Fold label, transport the original
point's variable null-homotopy by its actual linear change of frame.
This is an all-integer-degree statement at this point only. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalOrdinary DiagonalMixed DiagonalRight
open PointRecovery PointRecovery.Morita
open Characteristic.Upper (Ar H)
open DiagonalClasses (cycles cls cls_eq exacts)
open DiagonalEnriched (boundaries boundary_at)
universe u
variable {k I : Type u} [Field k] [Fintype I]
variable {F : P k I} {b : I → P k I} (hb : Splits F b)

abbrev printedPointFoldNativeEnd21 :=
  H (Z2.castProbe (nativeAllKoszulPrintedPointLabel31 hb))
    (Z2.castProbe (nativeAllKoszulPrintedPointLabel31 hb))

theorem printedPointFoldNativeVariable_boundary21 (i : I) (n : ℤ)
    (z : (printedPointFoldNativeEnd21 hb).X (n+1))
    (hz : (printedPointFoldNativeEnd21 hb).d (n+1) z = 0) :
    ∃ w : (printedPointFoldNativeEnd21 hb).X n,
      (printedPointFoldNativeEnd21 hb).d n w = (MvPowerSeries.X i : P k I) • z := by
  classical
  let T := PointRecovery.point hb
  let C := printedPointFoldNativeEnd21 hb
  let J (q : ℤ) : Ar T T q ≃ₗ[P k I] C.X q := Z2.replaceAr T T q
  have hJ (q : ℤ) (x : Ar T T q) :
      C.d q (J q x) = J (q+1) ((H T T).d q x) := Z2.change_d x
  obtain ⟨x,hx⟩ := (J (n+1)).surjective z
  have hx0 : (Maps T T).d (n+1) x = 0 := by
    apply (J ((n+1)+1)).injective
    calc
      _ = C.d (n+1) (J (n+1) x) := (hJ (n+1) x).symm
      _ = 0 := (congrArg (C.d (n+1)) hx).trans hz
      _ = _ := (map_zero (J ((n+1)+1))).symm
  have hd : (Maps T T).d n (PointRecovery.up hb T i n x) =
      (MvPowerSeries.X i : P k I) • x := by
    have hx0' : (Maps T (PointRecovery.point hb)).d (n+1) x = 0 := hx0
    simpa only [hx0',map_zero,add_zero] using PointRecovery.d_up hb T i n x
  refine ⟨J n (PointRecovery.up hb T i n x),?_⟩
  calc
    _ = J (n+1) ((Maps T T).d n (PointRecovery.up hb T i n x)) := hJ n _
    _ = J (n+1) ((MvPowerSeries.X i : P k I) • x) := congrArg (J (n+1)) hd
    _ = _ := by rw [map_smul,hx]

theorem printedPointFoldNativeVariableClass_zero21 (i : I) (n : ℤ)
    (z : DiagonalClasses.H (printedPointFoldNativeEnd21 hb) n) :
    (MvPowerSeries.X i : P k I) • z = 0 := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
  let C := printedPointFoldNativeEnd21 hb
  obtain ⟨x,rfl⟩ := (exacts C (m+1)).mkQ_surjective z
  have zero_class : cls C (m+1) (0 : cycles C (m+1)) = 0 := map_zero _
  rw [← map_smul, ← zero_class]
  apply (cls_eq _ _).mpr
  change ((MvPowerSeries.X i : P k I) • x.val - (0 : C.X (m+1))) ∈ boundaries C (m+1)
  rw [sub_zero]
  exact (boundary_at _).mpr (printedPointFoldNativeVariable_boundary21 hb i m x.val x.property)

#print axioms printedPointFoldNativeVariable_boundary21
#print axioms printedPointFoldNativeVariableClass_zero21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
