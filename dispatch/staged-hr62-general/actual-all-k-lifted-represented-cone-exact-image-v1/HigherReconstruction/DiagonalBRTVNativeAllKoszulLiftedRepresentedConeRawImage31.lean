import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftedRepresentedConeRawRead31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectConeRoofImage31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulClosedRepresentatives31
import HigherReconstruction.DiagonalBRTVDrinfeld34RepresentedConeIso31

/-! The exact represented-cone divisor is the image of the raw signed
cone-perfect divisor under the actual strict Hom-up ingress. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTable liftHZero_comp_map_surjective31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4700

theorem nativeAllKoszulLiftedRepresentedConeFamily_eq_rawImage31 :
    Table.drinfeld34RepresentedConeFamily31 (liftTable (actualKoszulCohsTable31 F))
        (nativeAllKoszulPerfectLabel31 s) =
      (nativeAllKoszulRawConePerfectDivisor31 s).map (nativeAllKoszulFullRawLiftedHZero31 F) := by
  let L := actualKoszulCohsTable31 F
  let S₀ := nativeAllKoszulFullRawHZero31 F
  let S := nativeAllKoszulFullRawLiftedHZero31 F
  let V := Table.drinfeld34RepresentedConeFamily31 (liftTable L) (nativeAllKoszulPerfectLabel31 s)
  let W := nativeAllKoszulRawConePerfectDivisor31 s
  letI : V.RespectsIso := Table.drinfeld34RepresentedCone_respectsIso31 (liftTable L)
    (nativeAllKoszulPerfectLabel31 s)
  apply MorphismProperty.ext
  intro X Y x
  change V x ↔ (W.map S) x
  constructor
  · intro hx
    rcases X with ⟨A⟩
    rcases Y with ⟨B⟩
    have h₀ : Function.Surjective (S₀.map (X:=A) (Y:=B)) :=
      nativeAllKoszulSourceStrictClass_surj31 (A:=A) (B:=B)
    have hs : Function.Surjective (S.map (X:=A) (Y:=B)) :=
      liftHZero_comp_map_surjective31 (T:=L) S₀ h₀
    obtain ⟨g, hg⟩ := hs x
    have hv : V (S.map g) := hg.symm ▸ hx
    have hw : W g := (nativeAllKoszulLiftedRepresentedCone_on_raw_viaStrict31 s g).mp hv
    exact hg ▸ W.map_mem_map S g hw
  · rintro ⟨A, B, g, hg, ⟨e⟩⟩
    have hv : V (S.map g) :=
      (nativeAllKoszulLiftedRepresentedCone_on_raw_viaStrict31 s g).mpr hg
    exact (V.arrow_mk_iso_iff e).mp hv

#print axioms nativeAllKoszulLiftedRepresentedConeFamily_eq_rawImage31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
