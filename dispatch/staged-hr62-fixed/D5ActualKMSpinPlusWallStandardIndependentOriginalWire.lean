import D5ActualKMSpinPlusWallSourceStandardIsoOriginalBase
import D5ActualKMSpinPlusWallOpenGluingOriginalWire

/-! Descend the same two original legs from the ordinary reciprocal
line into the independent original graph. Its contraction is the
already checked 5706 original Wire point, over the identical WallBase. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMNamedSixFaithfulTarget
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualKMSpinPlusWallStandardToIndependentOldRaw :
    ActualKMSpinPlusWallStandardLine K ⟶ independentOldRawScheme K :=
  (actualKMSpinPlusWallSourceStandardIso K).inv ≫
    actualKMSpinPlusWallOpenGluingToIndependentOldRaw K

theorem actualKMSpinPlusWallStandardToIndependentOldRaw_reads (b : Bool) :
    actualTwoOpenLeg (actualKMSpinPlusWallStandardLeft K) (actualKMSpinPlusWallStandardRight K) b ≫
        actualKMSpinPlusWallStandardToIndependentOldRaw K =
      actualTwoOpenLeg (actualKMSpinPlusWallUHalfToOriginal32 K) (actualKMSpinPlusWallVHalfToOriginal32 K) b := by
  let e := actualKMSpinPlusWallSourceStandardIso K
  let a := actualKMSpinPlusWallOpenGluingToIndependentOldRaw K
  let l := includeChart (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K) b
  have h := actualKMSpinPlusWallSourceStandardIso_read K b
  calc
    _ = (l ≫ e.hom) ≫ (e.inv ≫ a) := congrArg (fun f => f ≫ (e.inv ≫ a)) h.symm
    _ = l ≫ (e.hom ≫ e.inv ≫ a) := Category.assoc _ _ _
    _ = l ≫ a := congrArg (fun f => l ≫ f) (Iso.hom_inv_id_assoc e a)
    _ = _ := by
      cases b
      · exact actualKMSpinPlusWallOpenGluingToIndependentOldRaw_left K
      · exact actualKMSpinPlusWallOpenGluingToIndependentOldRaw_right K

theorem actualKMSpinPlusWallStandardToIndependentOldRaw_wire :
    actualKMSpinPlusWallStandardToIndependentOldRaw K ≫ independentOldRawWireProjection K =
      nativeOrdinaryReciprocalLineToBase (ActualKMSpinPlusWallBase K) ≫ actualKMSpinPlusWallPointToWire K := by
  let e := actualKMSpinPlusWallSourceStandardIso K
  let a := actualKMSpinPlusWallOpenGluingToIndependentOldRaw K
  let p := actualKMSpinPlusWallPointToWire K
  let q := nativeOrdinaryReciprocalLineToBase (ActualKMSpinPlusWallBase K)
  have hs : e.inv ≫ actualKMSpinPlusWallSourceToBase K = q := by
    exact (congrArg (fun f => e.inv ≫ f)
      (actualKMSpinPlusWallSourceStandardIso_overOriginalBase K).symm).trans (Iso.inv_hom_id_assoc e q)
  calc
    _ = e.inv ≫ (a ≫ independentOldRawWireProjection K) := Category.assoc _ _ _
    _ = e.inv ≫ (actualKMSpinPlusWallSourceToBase K ≫ p) :=
      congrArg (fun f => e.inv ≫ f) (actualKMSpinPlusWallOpenGluingToIndependentOldRaw_wire K)
    _ = (e.inv ≫ actualKMSpinPlusWallSourceToBase K) ≫ p := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun f => f ≫ p) hs

#print axioms actualKMSpinPlusWallStandardToIndependentOldRaw_reads
#print axioms actualKMSpinPlusWallStandardToIndependentOldRaw_wire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
