import HigherReconstruction.DiagonalBRTVTableHomLiftRawClassCone31
import HigherReconstruction.DiagonalBRTVNativeConeTestUniqueClass31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulConeMatrix31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHZeroToFirst31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectLabel31
import HigherReconstruction.DiagonalBRTVDrinfeld34PublishedLiteralPretriangulated31

/-! Read the represented-cone denominator on the exact lifted strict
arrow, with no first-localization comparison in its definition. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTable liftTableHZeroDown31 liftHZero_comp_coneOverClass31)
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
        ((nativeAllKoszulFullRawLiftedHZero31 F).map f) ↔
      nativeAllKoszulPerfectLabel31 s (nativeKoszulCone31 f) := by
  let S := nativeAllKoszulFullRawHZero31 F
  have c₀ : (L₀).ConeOverClass31 (X:=A) (Y:=B) (S.map f) (nativeKoszulCone31 f) := by
    refine ⟨nativeAllKoszulConeTest31 f, ?_, nativeAllKoszulConeRepresents31 f⟩
    change Table.degreeZero (nativeAllKoszulConeTest31 f).f =
      Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f)
    rw [nativeAllKoszulConeTest_f31 f]
  have c : (L₁).ConeOverClass31 (X:=A) (Y:=B)
      ((nativeAllKoszulFullRawLiftedHZero31 F).map f) (nativeKoszulCone31 f) :=
    liftHZero_comp_coneOverClass31 (T:=L₀) S f c₀
  constructor
  · rintro ⟨Z, hz, hZ⟩
    obtain ⟨m⟩ := Table.coneOverClass_match31 _ hz c
    exact (nativeAllKoszulLiftedPerfectLabel_match_viaRaw31 s m).mp hZ
  · intro hp
    exact ⟨nativeKoszulCone31 f, c, hp⟩

#print axioms nativeAllKoszulLiftedPerfectLabel_match_viaRaw31
#print axioms nativeAllKoszulLiftedRepresentedCone_on_raw_viaStrict31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
