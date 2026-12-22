import HigherReconstruction.DiagonalBRTVLiteralKoszulPerfNaturality31
import HigherReconstruction.DiagonalBRTVNativePerfStableMap31
import HigherReconstruction.DiagonalBRTVOriginalLiteralStableClasses31

/-! Equal H⁰ classes in the original literal matrix table have equal
images of their same strict arrows in the actual second K model.
Stable factorization is derived from the verified kernel criterion. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita BoundedCoh CategoryTheory
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} {Q T : Z2.Label F} (s : Fibre k R F)
variable (x y : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0)
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem literalKoszulCokPerfArrow_eq_of_class31
    (hnz : Function.Injective (fun p : P k I => F*p))
    (hxy : Table.degreeZero x = Table.degreeZero y) :
    literalKoszulCokPerfArrow31 s x = literalKoszulCokPerfArrow31 s y := by
  obtain ⟨P,hP,u,v,hfac⟩ := (originalLiteralStableCoker_class_iff31 s x y hnz).mp hxy
  have h := originalStalkPerf_stable_eq31
    (s.onLiteralClosedCoker31 x) (s.onLiteralClosedCoker31 y) P hP u v hfac
  exact congrArg (fun w => (nativeKoszulAfterPerf31 s).map w) h

theorem literalKoszulPerfArrow_eq_of_class31 (a : Affine F)
    (hnz : Function.Injective (fun p : P k I => F*p))
    (hxy : Table.degreeZero x = Table.degreeZero y) :
    (qKoszulPerf31 s).map ((KoszulBounded31.q31 F).map (literalKoszulStrictHom31 x)) =
      (qKoszulPerf31 s).map ((KoszulBounded31.q31 F).map (literalKoszulStrictHom31 y)) := by
  rw [literalKoszulPerfAug_conjugation31 s x a,literalKoszulPerfAug_conjugation31 s y a,
    literalKoszulCokPerfArrow_eq_of_class31 s x y hnz hxy]

#print axioms literalKoszulCokPerfArrow_eq_of_class31
#print axioms literalKoszulPerfArrow_eq_of_class31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
