import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawPerfectCone31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftedClassReads31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftHZeroFirstFac31
import HigherReconstruction.DiagonalBRTVNativeConeTestUniqueClass31
import HigherReconstruction.DiagonalBRTVHZeroIsoExactMatch31
import HigherReconstruction.DiagonalBRTVDrinfeld34PublishedLiteralPretriangulated31

/-! Identify the genuine represented-cone predicate on the given
all-K Hom lift with the preimage of the original R-defined perfect
denominator. No preservation of arbitrary tests by unnamed dg maps. -/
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
local notation "L" => liftTable (actualKoszulCohsTable31 F)
set_option maxRecDepth 4700

theorem nativeAllKoszulLiftedPerfectLabel_match31 {Z V : KoszulBounded31 F}
    (m : (L).Match Z V) :
    nativeAllKoszulPerfectLabel31 s Z ↔ nativeAllKoszulPerfectLabel31 s V := by
  let J := nativeAllKoszulLiftHZeroToFirst31 F
  let e := nativeAllKoszulLiftHZeroFirstFac31 F
  let t := Table.originalHZeroMatchIso31 (L) m
  exact nativeAllKoszulPerfectLabel_iso31 s ((e.app Z).symm ≪≫ J.mapIso t ≪≫ e.app V)

include Q₁ a h₁ in
theorem nativeAllKoszulLiftedPerfectDenomOnClass31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    Table.drinfeld34RepresentedConeFamily31 (L) (nativeAllKoszulPerfectLabel31 s)
      ((nativeAllKoszulFullRawLiftedHZero31 F).map f) ↔
    (nativeKoszulPerfectConeFamily31 s).inverseImage (nativeAllKoszulLiftHZeroToFirst31 F)
      ((nativeAllKoszulFullRawLiftedHZero31 F).map f) := by
  let c := nativeAllKoszulLiftedConeOverRawClass31 f
  let e := originalArrowIsoOfNatIso31 (nativeAllKoszulLiftHZeroFirstFac31 F) f
  have h := (nativeKoszulPerfectFamily_arrowIso_iff31 s e).trans
    (nativeAllKoszulPerfectFamily_on_raw31 s Q₁ a h₁ f)
  constructor
  · rintro ⟨Z,hZ,hP⟩
    obtain ⟨m⟩ := Table.coneOverClass_match31 _ hZ c
    exact h.mpr ((nativeAllKoszulLiftedPerfectLabel_match31 s m).mp hP)
  · intro hf
    exact ⟨nativeKoszulCone31 f,c,h.mp hf⟩

include Q₁ a h₁ in
theorem nativeAllKoszulLiftedPerfectDenom_eq31 :
    Table.drinfeld34RepresentedConeFamily31 (L) (nativeAllKoszulPerfectLabel31 s) =
      (nativeKoszulPerfectConeFamily31 s).inverseImage (nativeAllKoszulLiftHZeroToFirst31 F) := by
  apply MorphismProperty.ext
  intro A B f
  obtain ⟨g,hg⟩ := nativeAllKoszulRawLiftedClass_surj31 (A:=A.val) (B:=B.val) f
  rw [← hg]
  exact nativeAllKoszulLiftedPerfectDenomOnClass31 s Q₁ a h₁ g

#print axioms nativeAllKoszulLiftedPerfectLabel_match31
#print axioms nativeAllKoszulLiftedPerfectDenomOnClass31
#print axioms nativeAllKoszulLiftedPerfectDenom_eq31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
