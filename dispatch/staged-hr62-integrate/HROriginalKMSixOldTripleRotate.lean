import HROriginalKMSixProductTriples
import HROriginalKMSixPairSwapRing
import HROriginalKMPrincipalUnitFromFactor

/-! The specified original triple over a meets the actual b-d pair,
with pair rotation constructed by the real units in its ring. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixOldTripleRotate

open HROriginalKMSixProductTriples HROriginalKMSixPairSwapRing HROriginalKMSixChartSurfaceRingDiagram
open HROriginalKMSixChartActualPrincipalRings HROriginalKMPrincipalRingScheme HROriginalKMPrincipalUnitFromFactor
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (a b d : Option (Fin 5))

def originalSixTripleMiddleRead : originalSixChartRing K b →+* originalSixTripleProductRing K a b d :=
  (originalSixTripleFstRing K a b d).comp (originalSixPairSndRing K a b).hom

def originalSixTripleLastRead : originalSixChartRing K d →+* originalSixTripleProductRing K a b d :=
  (originalSixTripleSndRing K a b d).comp (originalSixPairSndRing K a d).hom

theorem originalSixTripleMiddleOld_agree :
    exactSpecMap (originalSixTripleMiddleRead K a b d) ≫ originalSixChartOpen K b =
      exactSpecMap (originalSixTripleFstRing K a b d) ≫ exactSpecMap (originalSixPairFstRing K a b).hom ≫
        originalSixChartOpen K a := by
  have h := (originalSixPairRing_native_pullback K a b).w
  unfold originalSixTripleMiddleRead exactSpecMap
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  change _ ≫ (Spec.map (originalSixPairSndRing K a b) ≫ originalSixChartOpen K b) =
    _ ≫ (Spec.map (originalSixPairFstRing K a b) ≫ originalSixChartOpen K a)
  rw [h]

theorem originalSixTripleLastOld_agree :
    exactSpecMap (originalSixTripleLastRead K a b d) ≫ originalSixChartOpen K d =
      exactSpecMap (originalSixTripleSndRing K a b d) ≫ exactSpecMap (originalSixPairFstRing K a d).hom ≫
        originalSixChartOpen K a := by
  have h := (originalSixPairRing_native_pullback K a d).w
  unfold originalSixTripleLastRead exactSpecMap
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  change _ ≫ (Spec.map (originalSixPairSndRing K a d) ≫ originalSixChartOpen K d) =
    _ ≫ (Spec.map (originalSixPairFstRing K a d) ≫ originalSixChartOpen K a)
  rw [h]

theorem originalSixTripleAcross_agree :
    exactSpecMap (originalSixTripleMiddleRead K a b d) ≫ originalSixChartOpen K b =
      exactSpecMap (originalSixTripleLastRead K a b d) ≫ originalSixChartOpen K d := by
  rw [originalSixTripleMiddleOld_agree, originalSixTripleLastOld_agree, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun v => v ≫ originalSixChartOpen K a) (originalSixTripleProductPullback K a b d).w

def originalSixTripleAcrossPair :
    Spec (CommRingCat.of (originalSixTripleProductRing K a b d)) ⟶ Spec (originalSixPairRing K b d) :=
  (originalSixPairRing_native_pullback K b d).lift
    (exactSpecMap (originalSixTripleMiddleRead K a b d)) (exactSpecMap (originalSixTripleLastRead K a b d))
    (originalSixTripleAcross_agree K a b d)

theorem originalSixTripleAcrossPair_read :
    originalSixTripleAcrossPair K a b d ≫ exactSpecMap (originalSixPairFstRing K b d).hom =
      exactSpecMap (originalSixTripleMiddleRead K a b d) :=
  (originalSixPairRing_native_pullback K b d).lift_fst _ _ _

def originalSixTripleReversedPair :
    Spec (CommRingCat.of (originalSixTripleProductRing K a b d)) ⟶ Spec (originalSixPairRing K b a) :=
  exactSpecMap (originalSixTripleFstRing K a b d) ≫ Spec.map (originalSixPairSwapRing K a b)

theorem originalSixTripleReversedPair_read :
    originalSixTripleReversedPair K a b d ≫ exactSpecMap (originalSixPairFstRing K b a).hom =
      exactSpecMap (originalSixTripleMiddleRead K a b d) := by
  have h := originalSixPairSwapRing_reads_snd K a b
  simp only [originalSixTripleReversedPair, exactSpecMap, originalSixTripleMiddleRead, Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change Spec.map (originalSixPairFstRing K b a ≫ originalSixPairSwapRing K a b ≫
      CommRingCat.ofHom (originalSixTripleFstRing K a b d)) =
    Spec.map (originalSixPairSndRing K a b ≫ CommRingCat.ofHom (originalSixTripleFstRing K a b d))
  rw [← Category.assoc, h]

private theorem originalSixTripleRotate_first_unit :
    IsUnit (originalSixTripleMiddleRead K a b d (originalSixPairFstDen K b d)) :=
  unit_read_of_native_factor (originalSixPairFstRing K b d).hom (originalSixPairFstDen K b d)
    (originalSixPairFstPrincipalEquiv K b d) (RingHom.ext (originalSixPairFstPrincipalEquiv_reads K b d))
    (originalSixTripleMiddleRead K a b d) (originalSixTripleAcrossPair K a b d) (originalSixTripleAcrossPair_read K a b d)

private theorem originalSixTripleRotate_second_unit :
    IsUnit (originalSixTripleMiddleRead K a b d (originalSixPairFstDen K b a)) :=
  unit_read_of_native_factor (originalSixPairFstRing K b a).hom (originalSixPairFstDen K b a)
    (originalSixPairFstPrincipalEquiv K b a) (RingHom.ext (originalSixPairFstPrincipalEquiv_reads K b a))
    (originalSixTripleMiddleRead K a b d) (originalSixTripleReversedPair K a b d) (originalSixTripleReversedPair_read K a b d)

private theorem originalSixTripleRotate_product_unit :
    IsUnit (originalSixTripleMiddleRead K a b d (originalSixPairFstDen K b d * originalSixPairFstDen K b a)) := by
  rw [map_mul]
  exact (originalSixTripleRotate_first_unit K a b d).mul (originalSixTripleRotate_second_unit K a b d)

def originalSixTripleRotateRing : originalSixTripleProductRing K b d a →+* originalSixTripleProductRing K a b d :=
  IsLocalization.Away.lift (S := originalSixTripleProductRing K b d a) (g := originalSixTripleMiddleRead K a b d)
    (originalSixPairFstDen K b d * originalSixPairFstDen K b a) (originalSixTripleRotate_product_unit K a b d)

theorem originalSixTripleRotateRing_read (x : originalSixChartRing K b) :
    originalSixTripleRotateRing K a b d (algebraMap (originalSixChartRing K b) (originalSixTripleProductRing K b d a) x) =
      originalSixTripleMiddleRead K a b d x :=
  IsLocalization.Away.lift_eq (S := originalSixTripleProductRing K b d a) (g := originalSixTripleMiddleRead K a b d)
    (originalSixPairFstDen K b d * originalSixPairFstDen K b a) (originalSixTripleRotate_product_unit K a b d) x

#print axioms originalSixTripleAcross_agree
#print axioms originalSixTripleAcrossPair_read
#print axioms originalSixTripleReversedPair_read
#print axioms originalSixTripleRotateRing_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixOldTripleRotate
