import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftedRepresentedConeRawImage31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectConeRawImageEq31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftHZeroFirstFac31
import HigherReconstruction.DiagonalBRTVOriginalOrdinaryArrowIsoTransport31

/-! Transport the already proved raw perfect-cone image through the
actual Hom-up ingress and its designated first comparison. This is the
represented denominator's image, not the image of a new predicate. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTable)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable [Fintype I]
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
set_option maxRecDepth 4700

include Q₁ a h₁ in
theorem nativeAllKoszulPerfectFamily_eq_liftedRepresentedImage31 :
    nativeKoszulPerfectConeFamily31 s =
      (Table.drinfeld34RepresentedConeFamily31 (liftTable (actualKoszulCohsTable31 F))
        (nativeAllKoszulPerfectLabel31 s)).map (nativeAllKoszulLiftHZeroToFirst31 F) := by
  let H := nativeAllKoszulLiftHZeroToFirst31 F
  let S := nativeAllKoszulFullRawLiftedHZero31 F
  let V := Table.drinfeld34RepresentedConeFamily31 (liftTable (actualKoszulCohsTable31 F))
    (nativeAllKoszulPerfectLabel31 s)
  let W := nativeAllKoszulRawConePerfectDivisor31 s
  have hS : S ⋙ H ≅ q31 F := nativeAllKoszulLiftHZeroFirstFac31 F
  have hV : V = W.map S := nativeAllKoszulLiftedRepresentedConeFamily_eq_rawImage31 s
  have hW : nativeKoszulPerfectConeFamily31 s = W.map (q31 F) :=
    nativeAllKoszulPerfectFamily_eq_rawConeImage31 s Q₁ a h₁
  calc
    nativeKoszulPerfectConeFamily31 s = W.map (q31 F) := hW
    _ = (W.map S).map H := by
      apply MorphismProperty.ext
      intro X Y x
      constructor
      · rintro ⟨A, B, g, hg, ⟨e⟩⟩
        exact ⟨S.obj A, S.obj B, S.map g, W.map_mem_map S g hg,
          ⟨originalArrowIsoOfNatIso31 hS g ≪≫ e⟩⟩
      · rintro ⟨U, Z, f, ⟨A, B, g, hg, ⟨e⟩⟩, ⟨i⟩⟩
        exact ⟨A, B, g, hg,
          ⟨(originalArrowIsoOfNatIso31 hS g).symm ≪≫ originalMapArrowIso31 H e ≪≫ i⟩⟩
    _ = V.map H := congrArg (fun W₀ => W₀.map H) hV.symm

#print axioms nativeAllKoszulPerfectFamily_eq_liftedRepresentedImage31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
