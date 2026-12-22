import D5ActualKMSpinPlusWallStandardIndependentOriginalWire
import D5ActualOrdinaryReciprocalLineMarkedBase

/-! Transport the verified reciprocal source into the same independent
32-chart original graph. The original Wire point and both native
halves remain literal under the marked projective line comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme HROriginalKMIndependentOldRawAtlas
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K]
local notation "Wb" => ActualKMSpinPlusWallBase K
local notation "E" => nativeOrdinaryMarkedProjectiveIso Wb

def actualKMSpinPlusWallMarkedLineToIndependentOldRaw :
    markedP1 Wb ⟶ independentOldRawScheme K :=
  (E).inv ≫ actualKMSpinPlusWallStandardToIndependentOldRaw K

private theorem fromMarkedLeg {A C D Z : Scheme.{u}} (e : C ≅ D)
    (l : A ⟶ C) (r : A ⟶ D) (g : C ⟶ Z) (h : l ≫ e.hom = r) :
    r ≫ (e.inv ≫ g) = l ≫ g := by
  calc
    _ = (l ≫ e.hom) ≫ (e.inv ≫ g) := congrArg (fun q => q ≫ (e.inv ≫ g)) h.symm
    _ = l ≫ (e.hom ≫ e.inv ≫ g) := Category.assoc _ _ _
    _ = _ := congrArg (fun q => l ≫ q) (Iso.hom_inv_id_assoc e g)

theorem actualKMSpinPlusWallMarkedLineToIndependentOldRaw_left :
    (exactPrincipalSpec (actualKMSpinPlusWallUSixthDenom K) ≫ nativeOrdinaryMarkedLeft Wb) ≫
      actualKMSpinPlusWallMarkedLineToIndependentOldRaw K = actualKMSpinPlusWallUHalfToOriginal32 K := by
  have he : actualKMSpinPlusWallStandardLeft K ≫ (E).hom =
      exactPrincipalSpec (actualKMSpinPlusWallUSixthDenom K) ≫ nativeOrdinaryMarkedLeft Wb := by
    rw [actualKMSpinPlusWallStandardLeft, Category.assoc, nativeOrdinaryMarkedProjectiveIso_read]
    rfl
  exact (fromMarkedLeg E _ _ (actualKMSpinPlusWallStandardToIndependentOldRaw K) he).trans
    (actualKMSpinPlusWallStandardToIndependentOldRaw_reads K false)

theorem actualKMSpinPlusWallMarkedLineToIndependentOldRaw_right :
    nativeOrdinaryMarkedRight Wb ≫ actualKMSpinPlusWallMarkedLineToIndependentOldRaw K =
      actualKMSpinPlusWallVHalfToOriginal32 K := by
  have he : actualKMSpinPlusWallStandardRight K ≫ (E).hom = nativeOrdinaryMarkedRight Wb :=
    nativeOrdinaryMarkedProjectiveIso_read Wb true
  exact (fromMarkedLeg E _ _ (actualKMSpinPlusWallStandardToIndependentOldRaw K) he).trans
    (actualKMSpinPlusWallStandardToIndependentOldRaw_reads K true)

theorem actualKMSpinPlusWallMarkedLineToIndependentOldRaw_wire :
    actualKMSpinPlusWallMarkedLineToIndependentOldRaw K ≫ independentOldRawWireProjection K =
      lineToBase Wb ≫ actualKMSpinPlusWallPointToWire K := by
  let p := actualKMSpinPlusWallPointToWire K
  have hb : (E).inv ≫ nativeOrdinaryReciprocalLineToBase Wb = lineToBase Wb :=
    (congrArg (fun f => (E).inv ≫ f) (nativeOrdinaryMarkedProjectiveIso_overBase Wb).symm).trans
      (Iso.inv_hom_id_assoc E (lineToBase Wb))
  calc
    _ = (E).inv ≫ (actualKMSpinPlusWallStandardToIndependentOldRaw K ≫ independentOldRawWireProjection K) :=
      Category.assoc _ _ _
    _ = (E).inv ≫ (nativeOrdinaryReciprocalLineToBase Wb ≫ p) :=
      congrArg (fun f => (E).inv ≫ f) (actualKMSpinPlusWallStandardToIndependentOldRaw_wire K)
    _ = ((E).inv ≫ nativeOrdinaryReciprocalLineToBase Wb) ≫ p := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun f => f ≫ p) hb

#print axioms actualKMSpinPlusWallMarkedLineToIndependentOldRaw_left
#print axioms actualKMSpinPlusWallMarkedLineToIndependentOldRaw_right
#print axioms actualKMSpinPlusWallMarkedLineToIndependentOldRaw_wire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
