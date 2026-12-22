import HigherReconstruction.DiagonalBRTVNativeFoldPerfectObjectsOfStrictFac31
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Algebra.Ring.Basic

/-! Apply the fully typed perfect-object transport to the already
proved strict comparison for the same actual first-quotient Fold. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 CategoryTheory PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

private abbrev nativePerfFoldOriginalTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => nativePerfFoldOriginalTable31 F

def nativeRActualBoundedFold31 (a : Affine F) :
    BoundedCoh R ⥤ Table.OriginalHZeroObj31 (ℒ) :=
  (nativeKoszulFunctor31 s ⋙ q31 F) ⋙ actualKoszulCohsDerivedFoldOnK31 a

def nativeRActualDerivedFold31 (a : Affine F) :
    FirstDerived R ⥤ Table.OriginalHZeroObj31 (ℒ) :=
  nativeKoszulDerived31 s ⋙ actualKoszulCohsDerivedFoldOnK31 a

private theorem nativeFoldAffine_nonzero31 (a : Affine F) : F ≠ 0 := by
  intro h
  have hz : F * (0 : P k I) = F * 1 := by simp only [h,zero_mul]
  exact zero_ne_one (a.nonzerodivisor hz)

theorem nativeRActualBoundedFold_projective_identZero31 (a : Affine F) {X : BoundedCoh R}
    (hX : NativeBoundedProjective31 X) :
    (ℒ).ident ((nativeRActualBoundedFold31 s a).obj X).val = 0 := by
  letI : IsDomain (P k I) := NoZeroDivisors.to_isDomain (P k I)
  exact nativeFoldBounded_projective_identZero_of_strictFac31 s (actualKoszulCohsDerivedFoldOnK31 a)
    (actualKoszulCohsDerivedFoldOnK_strict31 a) (nativeFoldAffine_nonzero31 a) hX

theorem nativeRActualDerivedFold_perfect_identZero31 (a : Affine F) {X : FirstDerived R}
    (hX : FirstDerivedPerfect31 X) : (ℒ).ident ((nativeRActualDerivedFold31 s a).obj X).val = 0 := by
  letI : IsDomain (P k I) := NoZeroDivisors.to_isDomain (P k I)
  exact nativeFoldDerived_perfect_identZero_of_strictFac31 s (actualKoszulCohsDerivedFoldOnK31 a)
    (actualKoszulCohsDerivedFoldOnK_strict31 a) (nativeFoldAffine_nonzero31 a) hX

#print axioms nativeRActualBoundedFold_projective_identZero31
#print axioms nativeRActualDerivedFold_perfect_identZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
