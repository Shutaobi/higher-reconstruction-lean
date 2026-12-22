import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftedRepresentedConeRawRead31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectConeRawImageEq31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftHZeroFirstFac31
import HigherReconstruction.DiagonalBRTVOriginalOrdinaryArrowIsoTransport31

/-! The forward half of the exact original perfect-family image. This
direction uses no fullness or object-surjectivity of the lifted ingress. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe u v w a b c

theorem originalRawImage_le_lifted_of_read31
    {C : Type u} {D : Type v} {E : Type w}
    [CategoryTheory.Category.{a} C] [CategoryTheory.Category.{b} D]
    [CategoryTheory.Category.{c} E]
    (S : C ⥤ D) (H : D ⥤ E) (q : C ⥤ E)
    (U : MorphismProperty E) (W : MorphismProperty C) (V : MorphismProperty D)
    (fac : S ⋙ H ≅ q) (rawImage : U = W.map q)
    (read : ∀ {A B : C} (f : A ⟶ B), W f → V (S.map f)) :
    U ≤ V.map H := by
  rw [rawImage]
  rintro X Y x ⟨A, B, f, hf, ⟨e⟩⟩
  exact ⟨S.obj A, S.obj B, S.map f, read f hf,
    ⟨originalArrowIsoOfNatIso31 fac f ≪≫ e⟩⟩

#print axioms originalRawImage_le_lifted_of_read31
end HigherReconstruction.PointRecovery.Morita

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31
open PointRecovery.Morita
open TableHomLift31 (liftTable)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
set_option maxRecDepth 4700

def nativeAllKoszulPerfectFamily_le_liftedRepresentedImage31
    (s : Fibre k R F) (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
    (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
      (actualKoszulCohsHZeroQuasi31 F)) :=
  originalRawImage_le_lifted_of_read31
    (nativeAllKoszulFullRawLiftedHZero31 F) (nativeAllKoszulLiftHZeroToFirst31 F) (q31 F)
    (nativeKoszulPerfectConeFamily31 s) (nativeAllKoszulRawConePerfectDivisor31 s)
    (Table.drinfeld34RepresentedConeFamily31 (liftTable (actualKoszulCohsTable31 F))
      (nativeAllKoszulPerfectLabel31 s))
    (nativeAllKoszulLiftHZeroFirstFac31 F)
    (nativeAllKoszulPerfectFamily_eq_rawConeImage31 s Q₁ a h₁)
    (fun {_ _} f hf => (nativeAllKoszulLiftedRepresentedCone_on_raw_viaStrict31 s f).mpr hf)

#print axioms nativeAllKoszulPerfectFamily_le_liftedRepresentedImage31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
