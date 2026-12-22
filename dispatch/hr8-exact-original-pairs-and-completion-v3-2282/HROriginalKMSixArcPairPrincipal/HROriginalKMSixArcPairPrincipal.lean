import HROriginalKMSixChartActualPrincipalRings
import HROriginalKMTensorPrincipalTransport
import HROriginalKMOriginalArcChartFunctor

/-! The literal principal intersections of all six charts commute with the
actual Cartan arc, preserving the (checked) first overlap projection.
No re-formation of a schematic kernel after an arc is used. -/

open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcPairPrincipal

open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalCartanBase HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixChartActualPrincipalRings
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctor
open HROriginalKMTensorUniversalTools HROriginalKMTensorPrincipalTransport
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalSixSurfaceWhole (a : Option (Fin 5)) :
    HROriginalWireBase.Surface K →+* originalSixChartRing K a :=
  (originalSixChartScalar K a).hom

def originalSixSurfacePair (a b : Option (Fin 5)) :
    HROriginalWireBase.Surface K →+* originalSixPairRing K a b :=
  (originalSixPairFstRing K a b).hom.comp (originalSixSurfaceWhole K a)

theorem originalSixSurfacePair_snd (a b : Option (Fin 5)) :
    (originalSixPairSndRing K a b).hom.comp (originalSixSurfaceWhole K b) =
      originalSixSurfacePair K a b :=
  (congrArg (fun f => f.hom) (originalSixPairRing_same_surface K a b)).symm

variable (c : K) (a b : Option (Fin 5))

def originalSixArcPairFstMap :
    firstArcTensor c (originalSixSurfaceWhole K a) →+* firstArcTensor c (originalSixSurfacePair K a b) :=
  originalChart_firstArcMap c (originalSixSurfaceWhole K a) (originalSixSurfacePair K a b)
    (originalSixPairFstRing K a b).hom rfl

def originalSixArcPairFstDen : firstArcTensor c (originalSixSurfaceWhole K a) :=
  chartToFirstArcTensor c (originalSixSurfaceWhole K a) (originalSixPairFstDen K a b)

local instance : Algebra (OriginalParameters K) (originalSixChartRing K a) :=
  originalWireArcChartAlgebra (originalSixSurfaceWhole K a)
local instance : Algebra (OriginalParameters K) (originalSixPairRing K a b) :=
  originalWireArcChartAlgebra (originalSixSurfacePair K a b)

private theorem firstPair_over_parameters :
    (originalSixPairFstRing K a b).hom.comp
        (algebraMap (OriginalParameters K) (originalSixChartRing K a)) =
      algebraMap (OriginalParameters K) (originalSixPairRing K a b) := by
  apply RingHom.ext
  intro x
  rfl

private theorem firstPair_literal_read :
    (originalSixPairFstPrincipalEquiv K a b).toRingHom.comp
        (algebraMap (originalSixChartRing K a) (Localization.Away (originalSixPairFstDen K a b))) =
      (originalSixPairFstRing K a b).hom :=
  RingHom.ext (originalSixPairFstPrincipalEquiv_reads K a b)

def originalSixArcPairFstPrincipalEquiv :
    Localization.Away (originalSixArcPairFstDen K c a b) ≃+*
      firstArcTensor c (originalSixSurfacePair K a b) := by
  letI : Algebra (OriginalParameters K) (Base K) := originalWireArcDiskAlgebra c
  exact actualTensorPrincipalTransport (OriginalParameters K) (Base K)
    (originalSixChartRing K a) (originalSixPairRing K a b) (originalSixPairFstDen K a b)
    (originalSixPairFstRing K a b).hom (firstPair_over_parameters K a b)
    (originalSixPairFstPrincipalEquiv K a b) (firstPair_literal_read K a b)

theorem originalSixArcPairFstPrincipalEquiv_reads (z : firstArcTensor c (originalSixSurfaceWhole K a)) :
    originalSixArcPairFstPrincipalEquiv K c a b
        (algebraMap (firstArcTensor c (originalSixSurfaceWhole K a))
          (Localization.Away (originalSixArcPairFstDen K c a b)) z) =
      originalSixArcPairFstMap K c a b z := by
  letI : Algebra (OriginalParameters K) (Base K) := originalWireArcDiskAlgebra c
  exact actualTensorPrincipalTransport_reads (OriginalParameters K) (Base K)
    (originalSixChartRing K a) (originalSixPairRing K a b) (originalSixPairFstDen K a b)
    (originalSixPairFstRing K a b).hom (firstPair_over_parameters K a b)
    (originalSixPairFstPrincipalEquiv K a b) (firstPair_literal_read K a b) z

#print axioms originalSixSurfacePair_snd
#print axioms originalSixArcPairFstPrincipalEquiv
#print axioms originalSixArcPairFstPrincipalEquiv_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcPairPrincipal
