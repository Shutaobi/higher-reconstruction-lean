import HigherReconstruction.DiagonalBRTVDrinfeld34RepresentedConeFamilyAtCone31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftedStrictClassCone31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHZeroToFirst31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectLabel31

/-! The exact lifted strict arrow and its signed native cone. The
original criterion is the instance of the abstract wrapped-arrow
criterion at the one literal Test now checked separately. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTable liftTableHZeroDown31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
local notation "L₀" => actualKoszulCohsTable31 F
local notation "L₁" => liftTable (actualKoszulCohsTable31 F)
set_option maxRecDepth 4700

theorem nativeAllKoszulLiftedPerfectLabel_match_viaRaw31 {X Y : KoszulBounded31 F}
    (m : (L₁).Match X Y) :
    nativeAllKoszulPerfectLabel31 s X ↔ nativeAllKoszulPerfectLabel31 s Y := by
  let D := liftTableHZeroDown31 (L₀) ⋙ nativeAllKoszulRawHZeroToFirst31 F
  let i := Table.originalHZeroMatchIso31 (L₁) m
  have e : (q31 F).obj X ≅ (q31 F).obj Y := D.mapIso i
  exact nativeAllKoszulPerfectLabel_iso31 s e

theorem nativeAllKoszulLiftedRepresentedCone_on_raw_viaStrict31
    {A B : KoszulBounded31 F} (f : A ⟶ B) :
    Table.drinfeld34RepresentedConeFamily31 (L₁) (nativeAllKoszulPerfectLabel31 s)
        (show (⟨A⟩ : Table.OriginalHZeroObj31 (L₁)) ⟶ ⟨B⟩ from
          nativeAllKoszulLiftedStrictClassForCone31 f) ↔
      nativeAllKoszulPerfectLabel31 s (nativeKoszulCone31 f) :=
  Table.drinfeld34RepresentedConeFamily_iff_of_markedCone31 (L₁)
    (nativeAllKoszulPerfectLabel31 s)
    (fun {_ _} m => nativeAllKoszulLiftedPerfectLabel_match_viaRaw31 s m)
    (nativeAllKoszulLiftedStrictClassForCone31 f)
    (nativeAllKoszulLiftedStrictClass_representsCone31 f)

#print axioms nativeAllKoszulLiftedPerfectLabel_match_viaRaw31
#print axioms nativeAllKoszulLiftedRepresentedCone_on_raw_viaStrict31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
