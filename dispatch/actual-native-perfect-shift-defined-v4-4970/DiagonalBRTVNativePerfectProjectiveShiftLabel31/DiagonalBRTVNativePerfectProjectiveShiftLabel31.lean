import HigherReconstruction.DiagonalBRTVNativeKoszulShiftDerived31
import HigherReconstruction.DiagonalBRTVNativeKoszulRestrictedShift31
import HigherReconstruction.DiagonalBRTVNativeKoszulPerfectProjectiveLabelWitness31
import HigherReconstruction.DiagonalBRTVNativePerfectIntegralShift31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveConeShift31

/-! Stability of the exact second perfect-object predicate under
the genuine signed projective shift. The shifted perfect witness
is the explicit bounded projective R-complex P[n], not an
independent perfect-marking hypothesis or a second-cone criterion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

theorem nativeKoszulPerfectProjectiveLabel_shift31 (n : ℤ)
    {A : actualKoszulFiniteProjectiveObj31 F} (hA : nativeKoszulPerfectProjectiveLabel31 s A) :
    nativeKoszulPerfectProjectiveLabel31 s (actualKoszulCohsProjectiveShift31 A n) := by
  obtain ⟨X,⟨P,hP,⟨i⟩⟩,⟨e⟩⟩ := hA
  let J := nativeKoszulDerived31 s
  let K := nativeKoszulShiftDerivedFunctor31 F n
  let e₀ := eqToIso (nativeKoszulDerived_projectedObj31 s P)
  let e₁ := eqToIso (nativeKoszulDerived_projectedObj31 s (nativeShift31 P n))
  let e₂ := (q31 F).mapIso (nativeKoszulRestrictedShiftIso31 s P n)
  let e₃ := nativeKoszulShiftDerivedObjIso31 F n (nativeKoszulObj31 s P)
  let e₄ := nativeKoszulShiftDerivedObjIso31 F n A.val
  refine ⟨(qAc R).obj (nativeShift31 P n), nativePerfectK31_of_projective (nativeShiftProjective31 n hP),?_⟩
  exact ⟨e₁ ≪≫ e₂.symm ≪≫ e₃.symm ≪≫ K.mapIso (e₀.symm ≪≫ J.mapIso i ≪≫ e) ≪≫ e₄⟩

#print axioms nativeKoszulPerfectProjectiveLabel_shift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
