import D5ActualKMSpinPlusWallOpenGluingToOriginal
import D5ActualKMSpinPlusWallUSixthWirePoint

/-! Descend the actual common wall scalars on the same two-open source.
The two maps on the overlap agree on the entire WallBase ring. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusWallSourceSchemeCover :
    Scheme.OpenCover.{0} (ActualKMSpinPlusWallOpenGluing K) :=
  Scheme.Cover.mkOfCovers Bool (side (ActualKMSpinPlusUHalf K) (ActualKMSpinPlusVHalf K))
    (includeChart (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K))
    (charts_cover (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K))
    (includeChart_open (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K))

private theorem actualKMSpinPlusWallSourceBase_agree :
    actualKMSpinPlusWallSourceLeft K ≫ exactSpecMap (actualKMSpinPlusWallUConstantMap K) =
      actualKMSpinPlusWallSourceRight K ≫
        exactSpecMap (Polynomial.C : ActualKMSpinPlusWallBase K →+* Polynomial (ActualKMSpinPlusWallBase K)) := by
  let B := ActualKMSpinPlusWallBase K
  let Q := ActualKMSpinPlusWallUMixed K
  let p : B →+* Polynomial B := Polynomial.C
  have h : (actualKMSpinPlusWallUOpenToMixed K).comp (actualKMSpinPlusWallUConstantMap K) =
      (actualKMSpinPlusWallVLineToMixed K).comp p := by
    apply RingHom.ext
    intro a
    change actualKMSpinPlusWallUOpenToMixed K
        (algebraMap (Polynomial B) (ActualKMSpinPlusWallUSixthOpen K) (Polynomial.C a)) =
      actualKMSpinPlusWallVLineToMixed K (Polynomial.C a)
    exact (actualKMSpinPlusWallUOpenToMixed_read K (Polynomial.C a)).trans
      (actualKMSpinPlusWallVLineToMixed_C K a).symm
  simpa only [actualKMSpinPlusWallSourceLeft, actualKMSpinPlusWallSourceRight, exactSpecMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp] using
    congrArg (fun f : B →+* Q => Spec.map (CommRingCat.ofHom f)) h

def actualKMSpinPlusWallSourceToBase :
    ActualKMSpinPlusWallOpenGluing K ⟶ Spec (CommRingCat.of (ActualKMSpinPlusWallBase K)) :=
  descend (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K)
    (exactSpecMap (actualKMSpinPlusWallUConstantMap K))
    (exactSpecMap (Polynomial.C : ActualKMSpinPlusWallBase K →+* Polynomial (ActualKMSpinPlusWallBase K)))
    (actualKMSpinPlusWallSourceBase_agree K)

theorem actualKMSpinPlusWallSourceToBase_left :
    includeChart (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K) false ≫
      actualKMSpinPlusWallSourceToBase K = exactSpecMap (actualKMSpinPlusWallUConstantMap K) :=
  descend_left _ _ _ _ _

theorem actualKMSpinPlusWallSourceToBase_right :
    includeChart (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K) true ≫
      actualKMSpinPlusWallSourceToBase K =
        exactSpecMap (Polynomial.C : ActualKMSpinPlusWallBase K →+* Polynomial (ActualKMSpinPlusWallBase K)) :=
  descend_right _ _ _ _ _

#print axioms actualKMSpinPlusWallSourceSchemeCover
#print axioms actualKMSpinPlusWallSourceBase_agree
#print axioms actualKMSpinPlusWallSourceToBase_left
#print axioms actualKMSpinPlusWallSourceToBase_right
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
