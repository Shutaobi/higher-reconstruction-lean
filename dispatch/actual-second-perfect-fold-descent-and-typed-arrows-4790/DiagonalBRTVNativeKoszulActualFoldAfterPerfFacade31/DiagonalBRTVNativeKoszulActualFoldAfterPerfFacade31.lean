import HigherReconstruction.DiagonalBRTVNativeKoszulActualFoldAfterPerf31
import Mathlib.CategoryTheory.Whiskering

/-! Whole functor and exact strict-projective facade for the same
second-quotient Fold. These are about the original localized functor,
not an arbitrary equivalence or a claimed dg comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

private abbrev nativeFoldSecondFacadeTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => nativeFoldSecondFacadeTable31 F

theorem nativeRActualFoldAfterPerf_fac31 (a : Affine F) :
    qPerf31 R ⋙ nativeRActualFoldAfterPerf31 s a = nativeRActualDerivedFold31 s a := by
  let H₂ := nativeKoszulActualFoldAfterPerf31 s a
  let R₁ := nativeKoszulDerived31 s
  let R₂ := nativeKoszulAfterPerf31 s
  let Q := qKoszulPerf31 s
  have hR : qPerf31 R ⋙ R₂ = R₁ ⋙ Q :=
    qPerf_lift_fac31 (R₁ ⋙ Q) (qKoszulPerf_inverts_native31 s)
  calc
    _ = (qPerf31 R ⋙ R₂) ⋙ H₂ := rfl
    _ = (R₁ ⋙ Q) ⋙ H₂ := congrArg (fun U : FirstDerived R ⥤ nativeKoszulSecondDerived31 s => U ⋙ H₂) hR
    _ = R₁ ⋙ (Q ⋙ H₂) := rfl
    _ = _ := congrArg (fun H : KoszulBounded31.derived31 F ⥤ Table.OriginalHZeroObj31 (ℒ) => R₁ ⋙ H)
      (nativeKoszulActualFoldAfterPerf_fac31 s a)

def nativeKoszulActualFoldAfterPerf_strict31 (a : Affine F) :
    ((actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ qKoszulPerf31 s) ⋙ nativeKoszulActualFoldAfterPerf31 s a ≅
      actualKoszulCohsStrictFold31 F :=
  Functor.associator (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) (qKoszulPerf31 s)
      (nativeKoszulActualFoldAfterPerf31 s a) ≪≫
    Functor.isoWhiskerLeft (actualKoszulCohsStrictInclusion31 F ⋙ q31 F)
      (eqToIso (nativeKoszulActualFoldAfterPerf_fac31 s a)) ≪≫ actualKoszulCohsDerivedFoldOnK_strict31 a

#print axioms nativeRActualFoldAfterPerf_fac31
#print axioms nativeKoszulActualFoldAfterPerf_strict31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
