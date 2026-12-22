import HigherReconstruction.DiagonalBRTVNativeFoldPerfectFamilyInversion31
import HigherReconstruction.DiagonalBRTVNativeRActualFoldPerfectObjects31

/-! Specialize the exact perfect-cone inversion to the original H₁.
Its perfect-object zero proof and strict Fold facade are the two
already checked same-model facts. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita CategoryTheory
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

theorem nativeKoszulActualFold_zeroOnOriginalPerfect31 (a : Affine F) :
    NativeFoldZeroOnOriginalPerfect31 s (actualKoszulCohsDerivedFoldOnK31 a) := by
  intro X hX
  exact nativeRActualDerivedFold_perfect_identZero31 s a (X:=X) hX

theorem nativeKoszulActualFold_inverts_nativePerfectFamily31 (a : Affine F) :
    (nativeKoszulPerfectConeFamily31 s).IsInvertedBy (actualKoszulCohsDerivedFoldOnK31 a) :=
  nativeFold_invertsPerfectFamilyOfStrictFac31 s (actualKoszulCohsDerivedFoldOnK31 a)
    (actualKoszulCohsDerivedFoldOnK_strict31 a) a (nativeKoszulActualFold_zeroOnOriginalPerfect31 s a)

#print axioms nativeKoszulActualFold_zeroOnOriginalPerfect31
#print axioms nativeKoszulActualFold_inverts_nativePerfectFamily31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
