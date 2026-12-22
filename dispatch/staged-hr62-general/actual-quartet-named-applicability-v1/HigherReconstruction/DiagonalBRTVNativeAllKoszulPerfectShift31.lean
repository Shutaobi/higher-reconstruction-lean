import HigherReconstruction.DiagonalBRTVNativePerfectProjectiveShiftLabel31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectLabel31

/-! Closure of the all-K perfect marker under the actual native shift.
Different source labels are allowed; the shifted perfect R witness is
still the actual shifted bounded projective complex. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

theorem nativeAllKoszulPerfectLabel_shift31 (n : ℤ)
    {A : KoszulBounded31 F} (hA : nativeAllKoszulPerfectLabel31 s A) :
    nativeAllKoszulPerfectLabel31 s (A.nativeKoszulShift31 n) := by
  obtain ⟨X,⟨P,hP,⟨i⟩⟩,⟨e⟩⟩ := hA
  let J := nativeKoszulDerived31 s
  let K := nativeKoszulShiftDerivedFunctor31 F n
  let e₀ := eqToIso (nativeKoszulDerived_projectedObj31 s P)
  let e₁ := eqToIso (nativeKoszulDerived_projectedObj31 s (nativeShift31 P n))
  let e₂ := (q31 F).mapIso (nativeKoszulRestrictedShiftIso31 s P n)
  let e₃ := nativeKoszulShiftDerivedObjIso31 F n (nativeKoszulObj31 s P)
  let e₄ := nativeKoszulShiftDerivedObjIso31 F n A
  refine ⟨(qAc R).obj (nativeShift31 P n), nativePerfectK31_of_projective (nativeShiftProjective31 n hP),?_⟩
  exact ⟨e₁ ≪≫ e₂.symm ≪≫ e₃.symm ≪≫ K.mapIso (e₀.symm ≪≫ J.mapIso i ≪≫ e) ≪≫ e₄⟩

#print axioms nativeAllKoszulPerfectLabel_shift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
