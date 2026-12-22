import D5ActualOrdinaryReciprocalLineMarkedLegs
import D5ActualTwoOpenLiteralGluingIso

/-! The ordinary reciprocal source is the existing marked native P¹
over the identical ring, with both affine chart arrows preserved. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (R : Type u) [CommRing R]

def nativeOrdinaryMarkedLeft : Spec (CommRingCat.of (Polynomial R)) ⟶ markedP1 R :=
  (nativeOrdinaryMarkedAffineIso R).inv ≫ lineInclude R false

def nativeOrdinaryMarkedRight : Spec (CommRingCat.of (Polynomial R)) ⟶ markedP1 R :=
  (nativeOrdinaryMarkedAffineIso R).inv ≫ lineInclude R true

instance nativeOrdinaryMarkedLeft_open : IsOpenImmersion (nativeOrdinaryMarkedLeft R) := by
  letI : IsOpenImmersion (lineInclude R false) := lineInclude_isOpen R false
  exact inferInstanceAs (IsOpenImmersion ((nativeOrdinaryMarkedAffineIso R).inv ≫ lineInclude R false))

instance nativeOrdinaryMarkedRight_open : IsOpenImmersion (nativeOrdinaryMarkedRight R) := by
  letI : IsOpenImmersion (lineInclude R true) := lineInclude_isOpen R true
  exact inferInstanceAs (IsOpenImmersion ((nativeOrdinaryMarkedAffineIso R).inv ≫ lineInclude R true))

theorem nativeOrdinaryMarked_exactIntersection :
    IsPullback (nativeOrdinaryLinePositiveSpec R) (nativeOrdinaryLineInverseSpec R)
      (nativeOrdinaryMarkedLeft R) (nativeOrdinaryMarkedRight R) := by
  refine (lineChart_pair R).of_iso (nativeOrdinaryMarkedCommonIso R)
    (nativeOrdinaryMarkedAffineIso R) (nativeOrdinaryMarkedAffineIso R) (Iso.refl (markedP1 R))
    (nativeOrdinaryMarkedPositive_reads R) (nativeOrdinaryMarkedInverse_reads R) ?_ ?_
  · simp only [nativeOrdinaryMarkedLeft, Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
  · simp only [nativeOrdinaryMarkedRight, Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]

theorem nativeOrdinaryMarked_covers (z : markedP1 R) :
    ∃ (b : Bool) (y : side (Spec (CommRingCat.of (Polynomial R))) (Spec (CommRingCat.of (Polynomial R))) b),
      (actualTwoOpenLeg (nativeOrdinaryMarkedLeft R) (nativeOrdinaryMarkedRight R) b).base y = z := by
  obtain ⟨b, y, hy⟩ := lineChart_cover R z
  let e := nativeOrdinaryMarkedAffineIso R
  have h : e.inv.base (e.hom.base y) = y := by
    simp only [← Scheme.comp_base_apply, Iso.hom_inv_id]
    rfl
  cases b with
  | false =>
    refine ⟨false, e.hom.base y, ?_⟩
    change (e.inv ≫ lineInclude R false).base (e.hom.base y) = z
    rw [Scheme.comp_base_apply, h, hy]
  | true =>
    refine ⟨true, e.hom.base y, ?_⟩
    change (e.inv ≫ lineInclude R true).base (e.hom.base y) = z
    rw [Scheme.comp_base_apply, h, hy]

def nativeOrdinaryMarkedProjectiveIso : NativeOrdinaryReciprocalLine R ≅ markedP1 R :=
  actualTwoOpenGluingIso (nativeOrdinaryLinePositiveSpec R) (nativeOrdinaryLineInverseSpec R)
    (nativeOrdinaryMarkedLeft R) (nativeOrdinaryMarkedRight R)
    (nativeOrdinaryMarked_covers R) (nativeOrdinaryMarked_exactIntersection R)

theorem nativeOrdinaryMarkedProjectiveIso_read (b : Bool) :
    nativeOrdinaryReciprocalLineIncl R b ≫ (nativeOrdinaryMarkedProjectiveIso R).hom =
      actualTwoOpenLeg (nativeOrdinaryMarkedLeft R) (nativeOrdinaryMarkedRight R) b :=
  actualTwoOpenGluingIso_read _ _ _ _ _ _ b

#print axioms nativeOrdinaryMarked_exactIntersection
#print axioms nativeOrdinaryMarked_covers
#print axioms nativeOrdinaryMarkedProjectiveIso_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
end
