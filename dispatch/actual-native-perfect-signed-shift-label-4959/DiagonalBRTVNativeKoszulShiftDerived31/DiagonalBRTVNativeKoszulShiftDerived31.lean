import HigherReconstruction.DiagonalBRTVNativeKoszulShiftMaps31

/-! Descend the literal signed K-shift through the already fixed
native q31, keeping its exact projected object. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] (F : P k I)

theorem nativeKoszulShiftStrict_inverts31 (n : ℤ) :
    (quasi31 F).IsInvertedBy (nativeKoszulShiftStrictFunctor31 F n ⋙ q31 F) := by
  intro A B f hf
  change IsIso ((q31 F).map (nativeKoszulShiftHom31 f n))
  exact q31_inverts (nativeKoszulShiftHom31 f n) (nativeKoszulShiftHom_quasi31 f n hf)

def nativeKoszulShiftDerivedFunctor31 (n : ℤ) : derived31 F ⥤ derived31 F :=
  Localization.Construction.lift (nativeKoszulShiftStrictFunctor31 F n ⋙ q31 F)
    (nativeKoszulShiftStrict_inverts31 F n)

def nativeKoszulShiftDerivedObjIso31 (n : ℤ) (A : KoszulBounded31 F) :
    (nativeKoszulShiftDerivedFunctor31 F n).obj ((q31 F).obj A) ≅
      (q31 F).obj (A.nativeKoszulShift31 n) :=
  eqToIso (congrArg (fun G : KoszulBounded31 F ⥤ derived31 F => G.obj A)
    (Localization.Construction.fac (nativeKoszulShiftStrictFunctor31 F n ⋙ q31 F)
      (nativeKoszulShiftStrict_inverts31 F n)))

#print axioms nativeKoszulShiftStrict_inverts31
#print axioms nativeKoszulShiftDerivedFunctor31
#print axioms nativeKoszulShiftDerivedObjIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
