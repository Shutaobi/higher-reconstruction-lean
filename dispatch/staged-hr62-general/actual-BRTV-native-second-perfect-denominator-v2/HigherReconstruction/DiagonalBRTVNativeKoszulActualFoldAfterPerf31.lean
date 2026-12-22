import HigherReconstruction.DiagonalBRTVNativeKoszulActualFoldInvertsPerfectCone31

/-! The genuine second-quotient Fold from the original K category.
Its restriction is the same first-quotient Fold, with exact arrow
readback also from the original R double quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita CategoryTheory
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

private abbrev nativeSecondFoldLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => nativeSecondFoldLiteralTable31 F

def nativeKoszulActualFoldAfterPerf31 (a : Affine F) :
    nativeKoszulSecondDerived31 s ⥤ Table.OriginalHZeroObj31 (ℒ) :=
  Localization.Construction.lift (actualKoszulCohsDerivedFoldOnK31 a)
    (nativeKoszulActualFold_inverts_nativePerfectFamily31 s a)

theorem nativeKoszulActualFoldAfterPerf_fac31 (a : Affine F) :
    qKoszulPerf31 s ⋙ nativeKoszulActualFoldAfterPerf31 s a = actualKoszulCohsDerivedFoldOnK31 a :=
  Localization.Construction.fac (actualKoszulCohsDerivedFoldOnK31 a)
    (nativeKoszulActualFold_inverts_nativePerfectFamily31 s a)

def nativeRActualFoldAfterPerf31 (a : Affine F) :
    SecondDerived31 R ⥤ Table.OriginalHZeroObj31 (ℒ) :=
  nativeKoszulAfterPerf31 s ⋙ nativeKoszulActualFoldAfterPerf31 s a

#print axioms nativeKoszulActualFoldAfterPerf31
#print axioms nativeKoszulActualFoldAfterPerf_fac31
#print axioms nativeRActualFoldAfterPerf31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
