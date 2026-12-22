import HROriginalKMRawAllNativeGlue

/-! Comparison of the original raw graph overlaps with the native
intersections of the actual 32-chart cover. The comparison maps are
open immersions and respect both actual legs. Surjectivity is kept
separate until the inverse-range argument is established. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawNativeAtlasCompare

open HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix HROriginalKMRawAllNativeGlue
open HROriginalKMRawNativeSamePair HROriginalKMRawNativeMixedPair UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

attribute [local instance] actualRawFrameIntoSix_open

def nativeOriginalRawOpenCover : Scheme.OpenCover.{u} (literalSixChartScheme K) :=
  (actualRawFramesCoverSix K).ulift

def nativeRawAtlasCompare :
    (nativeOriginalRawOpenCover K).gluedCover.glued ≅ literalSixChartScheme K :=
  asIso (nativeOriginalRawOpenCover K).fromGlued

theorem nativeRawAtlasCompare_reads (a : Bool × (Fin 4 → Bool)) :
    (nativeOriginalRawOpenCover K).gluedCover.ι (ULift.up a) ≫ (nativeRawAtlasCompare K).hom =
      actualRawFrameIntoSix K a.1 a.2 :=
  (nativeOriginalRawOpenCover K).ι_fromGlued (ULift.up a)

abbrev NativeRawTargetPair (s t : Bool) (f g : Fin 4 → Bool) : Scheme.{u} :=
  pullback (actualRawFrameIntoSix K s f) (actualRawFrameIntoSix K t g)

def originalRawSamePairToTarget (s : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff g f ⊆ J) : RawSamePairScheme K s f J ⟶ NativeRawTargetPair K s s f g :=
  pullback.lift (rawSamePairLeft K s f J) (rawSamePairRight K s f g J h) (originalRawSamePairNativeGlue K s f g J h)

def originalRawMixedPairToTarget (s t : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff g f ⊆ J) : RawMixedPairScheme K s f J ⟶ NativeRawTargetPair K s t f g :=
  pullback.lift (rawMixedPairLeft K s f J) (rawMixedPairRight K s t f g J h) (originalRawMixedPairNativeGlue K s t f g J h)

theorem originalRawSamePairToTarget_fst (s : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff g f ⊆ J) :
    originalRawSamePairToTarget K s f g J h ≫ pullback.fst (actualRawFrameIntoSix K s f) (actualRawFrameIntoSix K s g) =
      rawSamePairLeft K s f J := pullback.lift_fst _ _ _

theorem originalRawSamePairToTarget_snd (s : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff g f ⊆ J) :
    originalRawSamePairToTarget K s f g J h ≫ pullback.snd (actualRawFrameIntoSix K s f) (actualRawFrameIntoSix K s g) =
      rawSamePairRight K s f g J h := pullback.lift_snd _ _ _

theorem originalRawSamePairToTarget_open (s : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff g f ⊆ J) : IsOpenImmersion (originalRawSamePairToTarget K s f g J h) := by
  let a := pullback.fst (actualRawFrameIntoSix K s f) (actualRawFrameIntoSix K s g)
  letI : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (pullback.fst (actualRawFrameIntoSix K s f) (actualRawFrameIntoSix K s g)))
  letI : IsOpenImmersion (originalRawSamePairToTarget K s f g J h ≫ a) := by
    change IsOpenImmersion (originalRawSamePairToTarget K s f g J h ≫ pullback.fst _ _)
    rw [originalRawSamePairToTarget_fst]
    exact rawSamePairLeft_open K s f J
  exact IsOpenImmersion.of_comp _ a

theorem originalRawMixedPairToTarget_fst (s t : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff g f ⊆ J) :
    originalRawMixedPairToTarget K s t f g J h ≫ pullback.fst (actualRawFrameIntoSix K s f) (actualRawFrameIntoSix K t g) =
      rawMixedPairLeft K s f J := pullback.lift_fst _ _ _

theorem originalRawMixedPairToTarget_snd (s t : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff g f ⊆ J) :
    originalRawMixedPairToTarget K s t f g J h ≫ pullback.snd (actualRawFrameIntoSix K s f) (actualRawFrameIntoSix K t g) =
      rawMixedPairRight K s t f g J h := pullback.lift_snd _ _ _

theorem originalRawMixedPairToTarget_open (s t : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff g f ⊆ J) : IsOpenImmersion (originalRawMixedPairToTarget K s t f g J h) := by
  let a := pullback.fst (actualRawFrameIntoSix K s f) (actualRawFrameIntoSix K t g)
  letI : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (pullback.fst (actualRawFrameIntoSix K s f) (actualRawFrameIntoSix K t g)))
  letI : IsOpenImmersion (originalRawMixedPairToTarget K s t f g J h ≫ a) := by
    change IsOpenImmersion (originalRawMixedPairToTarget K s t f g J h ≫ pullback.fst _ _)
    rw [originalRawMixedPairToTarget_fst]
    exact rawMixedPairLeft_open K s f J
  exact IsOpenImmersion.of_comp _ a

#print axioms nativeRawAtlasCompare_reads
#print axioms originalRawSamePairToTarget_fst
#print axioms originalRawSamePairToTarget_snd
#print axioms originalRawSamePairToTarget_open
#print axioms originalRawMixedPairToTarget_fst
#print axioms originalRawMixedPairToTarget_snd
#print axioms originalRawMixedPairToTarget_open

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawNativeAtlasCompare
