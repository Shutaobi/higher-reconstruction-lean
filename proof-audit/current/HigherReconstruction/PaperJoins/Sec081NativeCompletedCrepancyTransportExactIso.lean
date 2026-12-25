import HigherReconstruction.PaperJoins.Sec081ActualLiteralKMCrepancyNamedDualityReader
import HROriginalKMPublishedIndependentCompleted

/-! The actual independent completed geometry and native six chart End
calculation are not definitionally the same scheme. Their already proved
canonical over-target iso is used to transport the derived canonical
crepancy to exactly the native proper map used by the signed Čech rows. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted HROriginalKMSixCompletedGlued
open HROriginalKMSixCompletedContraction
open GenericDoubleRoot Singular
universe u v w
set_option autoImplicit false
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i^2 = -1}
variable {old : NativeOriginalKMRationalResidueRead81 K}
variable {top : NativeOriginalKMArcTopRead81 c i hi old}
variable (D : NativeOriginalKMCrepancyGDRead81.{u,v,w} c i hi old top)

/-- The two actual contraction maps are related over the literal same
completed target by the canonical graph-comparison iso, not an arbitrary
comparison between geometries. -/
theorem nativeOriginalCompletedGDTransport_square81 :
    (nativeToPublishedIndependentCompleted K c i hi).hom ≫ original81DualityFC K c i hi =
      originalSixCompletedContraction K c i hi :=
  nativeToPublishedIndependentCompleted_reads_contraction K c i hi

/-- Ordinary derived pullback along the fixed isomorphism equals its
exceptional inverse image (relative dimension zero). Compose actual
proper duality at the structure object of the original target. -/
structure NativeOriginalCompletedNativeGDTransport81 where
  Xn : NativeActualSchemeQCReadForDuality81.{u,v,w} (originalSixCompletedGlued K c i hi)
  isoPull : NativeActualNamedFlatPullRead81 (nativeToPublishedIndependentCompleted K c i hi).hom D.Xc Xn
  nativeSharp : NativeActualNamedProperShriekRead81 (originalSixCompletedContraction K c i hi) D.Yc Xn
  compositionAtUnit : isoPull.pull.obj (D.fcSharp.upper.obj D.Yc.O) ≅
    nativeSharp.upper.obj D.Yc.O

variable {D}

def NativeOriginalCompletedNativeGDTransport81.crepant
    (A : NativeOriginalCompletedNativeGDTransport81 D) :
    A.nativeSharp.upper.obj D.Yc.O ≅ A.Xn.O :=
  A.compositionAtUnit.symm.trans
    ((A.isoPull.pull.mapIso D.completedCrepantIso).trans A.isoPull.structureRead)

#print axioms nativeOriginalCompletedGDTransport_square81
#print axioms NativeOriginalCompletedNativeGDTransport81.crepant
end HigherReconstruction.D5ActualAffine
end
