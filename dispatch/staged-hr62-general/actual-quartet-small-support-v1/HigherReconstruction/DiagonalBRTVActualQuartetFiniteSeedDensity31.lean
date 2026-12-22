import HigherReconstruction.DiagonalBRTVActualQuartetFiniteSeedLabels31
import HigherReconstruction.DiagonalBRTVLiteralFinSkeletonFixedMatch31
import HigherReconstruction.DiagonalBRTVTableHomLiftEquivalence31
import HigherReconstruction.DiagonalBRTVQuartetOrdinaryFamilyHits31

/-! The same actual finite-label seed inclusions are H⁰ dense.
The literal code is the fixed normalized code and its two actual
permutation classes. The other witnesses are the exact original
Fold/right/left equivalences already used for the seed labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient PointRecovery.Morita KoszulBounded31
open SYStalk.OmegaCup31
open TableHomLift31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
variable (h₂ : (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
  (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁))
variable (hK : NativeAllKoszulPublishedVerdier31 s Q) (hCW : CW93PublishedFiniteStatement31 k R)
variable (d : ℕ) (hcard : Fintype.card I = d+1)
variable (hObj : SecondDerivedMCMStalkCover31 R d) (hOn : SecondDerivedEntryCokMapsOnto31 k s)
set_option maxRecDepth 4700


theorem actualQuartetFiniteLiteralSeeds_hit31 :
    QuartetFamilyHits31 (actualQuartetFiniteSeedHZeroLabel31 (k:=k) (I:=I) (F:=F)) := by
  intro Z
  let L := (Z2.literal (algebraMap k (P k I)) F).dg
  let A := literalFiniteIndexNormalizeFactor31 Z.val.down
  let m := literalFinSkeleton_fixedMatch31 (algebraMap k (P k I)) Z.val
  let j : (⟨literalFiniteIndexSkeletonLabel31 A⟩ : Table.OriginalHZeroObj31 L) ≅ ⟨Z.val⟩ :=
    ⟨Table.degreeZero m.f,Table.degreeZero m.g,m.gf,m.fg⟩
  exact ⟨A,⟨(liftTableHZeroEquivalence31 L).functor.mapIso j⟩⟩

theorem actualQuartetFiniteProjectiveSeeds_hit31 :
    QuartetFamilyHits31 (fun A =>
      (⟨actualQuartetFiniteProjectiveSeedLabel31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn A⟩ :
        Table.OriginalHZeroObj31 Q₂.dg)) := by
  let E := actualQuartetFiniteProjectiveSeedEquiv31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn
  exact quartetFamilyHits_inverseImage31 E actualQuartetFiniteSeedHZeroLabel31
    (actualQuartetFiniteLiteralSeeds_hit31 (k:=k) (I:=I) (F:=F))

theorem actualQuartetFiniteCommonSeeds_hit31 :
    QuartetFamilyHits31 (actualQuartetFiniteCommonSeedObj31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn) := by
  let E := (nativeAllKoszulSecondRightQuasiEquiv31 s Q Q₁ Q₂ a h₁ h₂ hK).originalHZeroEquiv31
  exact quartetFamilyHits_image31 E _
    (actualQuartetFiniteProjectiveSeeds_hit31 s Q₁ Q₂ a h₁ h₂ hCW d hcard hObj hOn)

theorem actualQuartetFiniteWordSeeds_hit31 :
    QuartetFamilyHits31 (fun A =>
      (⟨actualQuartetFiniteWordSeedLabel31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn A⟩ :
        Table.OriginalHZeroObj31 (nativeWordTable31 k (nativePerfectK31 R)))) := by
  let E := (nativeWordAllKoszulLeftQuasiEquiv31 s Q a hK).originalHZeroEquiv31
  exact quartetFamilyHits_inverseImage31 E _
    (actualQuartetFiniteCommonSeeds_hit31 s Q Q₁ Q₂ a h₁ h₂ hK hCW d hcard hObj hOn)

#print axioms actualQuartetFiniteLiteralSeeds_hit31
#print axioms actualQuartetFiniteProjectiveSeeds_hit31
#print axioms actualQuartetFiniteCommonSeeds_hit31
#print axioms actualQuartetFiniteWordSeeds_hit31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
