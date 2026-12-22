import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftedRepresentedConeRawRead31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectConeRawImageEq31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftHZeroFirstFac31
import HigherReconstruction.DiagonalBRTVOriginalOrdinaryArrowIsoTransport31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftedIngressFullViaHomotopy31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftedIngressFixedLabelCover31

/-! The reverse inclusion for the exact first localization. Lift a
represented arrow by fullness on its same two original labels. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe u v w a b c

theorem originalLiftedImage_le_raw_of_full_read31
    {C : Type u} {D : Type v} {E : Type w}
    [CategoryTheory.Category.{a} C] [CategoryTheory.Category.{b} D]
    [CategoryTheory.Category.{c} E]
    (S : C ⥤ D) (H : D ⥤ E) (q : C ⥤ E) [S.Full]
    (U : MorphismProperty E) (W : MorphismProperty C) (V : MorphismProperty D)
    (fac : S ⋙ H ≅ q) (rawImage : U = W.map q) (cover : Function.Surjective S.obj)
    (read : ∀ {A B : C} (f : A ⟶ B), V (S.map f) → W f) :
    V.map H ≤ U := by
  rw [rawImage]
  rintro X Y x ⟨A, B, f, hf, ⟨e⟩⟩
  obtain ⟨A₀, rfl⟩ := cover A
  obtain ⟨B₀, rfl⟩ := cover B
  obtain ⟨g, hg⟩ := S.map_surjective f
  subst f
  exact ⟨A₀, B₀, g, read g hf,
    ⟨(originalArrowIsoOfNatIso31 fac g).symm ≪≫ e⟩⟩

#print axioms originalLiftedImage_le_raw_of_full_read31
end HigherReconstruction.PointRecovery.Morita

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTable)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
set_option maxRecDepth 4700

def nativeAllKoszulLiftedRepresentedImage_le_perfectFamily31
    (s : Fibre k R F) (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
    (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
      (actualKoszulCohsHZeroQuasi31 F)) :=
  let S := nativeAllKoszulFullRawLiftedHZero31 F
  letI : S.Full := nativeAllKoszulFullRawLiftedHZero_full31 F
  originalLiftedImage_le_raw_of_full_read31
    S (nativeAllKoszulLiftHZeroToFirst31 F) (q31 F)
    (nativeKoszulPerfectConeFamily31 s) (nativeAllKoszulRawConePerfectDivisor31 s)
    (Table.drinfeld34RepresentedConeFamily31 (liftTable (actualKoszulCohsTable31 F))
      (nativeAllKoszulPerfectLabel31 s))
    (nativeAllKoszulLiftHZeroFirstFac31 F)
    (nativeAllKoszulPerfectFamily_eq_rawConeImage31 s Q₁ a h₁)
    (nativeAllKoszulFullRawLiftedHZero_obj_surjective31 F)
    (fun {_ _} f hf => (nativeAllKoszulLiftedRepresentedCone_on_raw_viaStrict31 s f).mp hf)

#print axioms nativeAllKoszulLiftedRepresentedImage_le_perfectFamily31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
