import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftHZeroFirstFac31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectFamilyArrowIso31
import HigherReconstruction.DiagonalBRTVOriginalOrdinaryArrowIsoTransport31

/-! No new arrow-lifting assumption: every native perfect divisor
already stores a raw R-arrow and the exact derived Arrow iso. The
same strict restriction supplies its class in the raised K H⁰. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTable)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4700

theorem nativeAllKoszulPerfectFamily_eq_preMap31 :
    nativeKoszulPerfectConeFamily31 s =
      ((nativeKoszulPerfectConeFamily31 s).inverseImage (nativeAllKoszulLiftHZeroToFirst31 F)).map
        (nativeAllKoszulLiftHZeroToFirst31 F) := by
  let J := nativeAllKoszulLiftHZeroToFirst31 F
  let W := nativeKoszulPerfectConeFamily31 s
  apply MorphismProperty.ext
  intro X Y f
  constructor
  · rintro ⟨A,B,t,ht,⟨i⟩⟩
    let k := nativeKoszulHom31 s t
    let e₀ := originalArrowIsoOfNatIso31 (nativeAllKoszulLiftHZeroFirstFac31 F) k
    let e₁ : CategoryTheory.Arrow.mk ((q31 F).map k) ≅
        CategoryTheory.Arrow.mk ((qAc R ⋙ nativeKoszulDerived31 s).map t) :=
      eqToIso (congrArg (fun z => CategoryTheory.Arrow.mk z) (nativeKoszulDerived_map31 s t).symm)
    let e := e₀ ≪≫ e₁ ≪≫ i
    have hf : W f := ⟨A,B,t,ht,⟨i⟩⟩
    exact ⟨_,_,(nativeAllKoszulFullRawLiftedHZero31 F).map k,
      (nativeKoszulPerfectFamily_arrowIso_iff31 s e).mpr hf,⟨e⟩⟩
  · rintro ⟨A,B,t,ht,⟨e⟩⟩
    exact (nativeKoszulPerfectFamily_arrowIso_iff31 s e).mp ht

#print axioms nativeAllKoszulPerfectFamily_eq_preMap31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
