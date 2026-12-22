import HROriginalKMOriginalArcChartCompletedRings
import Mathlib.Algebra.Category.Ring.Constructions

/-!
The actual base change rings of a marked original chart satisfy their
two actual categorical pushout properties.  This does not use
commutation of schematic closure with a nonflat arc.
-/

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcTensorPushouts

open GenericDoubleRoot Weyl Singular HROriginalKMOriginalArcChartCompletedRings
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
universe u
variable {K : Type u} [Field K]
variable (c : K)
variable {E : Type u} [CommRing E]
variable (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E)

theorem originalChart_arc_ring_pushout :
    IsPushout (CommRingCat.ofHom (parameter c)) (CommRingCat.ofHom (q.comp (originalBToSurface K)))
      (CommRingCat.ofHom (diskToFirstArcTensor c q)) (CommRingCat.ofHom (chartToFirstArcTensor c q)) := by
  letI : Algebra (OriginalParameters K) (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra (OriginalParameters K) E := originalWireArcChartAlgebra q
  exact IsPushout.of_isColimit (CommRingCat.pushoutCoconeIsColimit (OriginalParameters K) (Base K) E)

variable [CharZero K]

theorem originalChart_completion_ring_pushout (i : K) (hi : i ^ 2 = -1) :
    IsPushout (CommRingCat.ofHom (morphism c)) (CommRingCat.ofHom (affineTargetToFirstArc c q i hi))
      (CommRingCat.ofHom (completedTargetToSecondArcTensor c q i hi))
      (CommRingCat.ofHom (firstArcToSecondArcTensor c q i hi)) := by
  letI : Algebra (Surface c) (firstArcTensor c q) := chartAffineContractionAlgebra c q i hi
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  exact IsPushout.of_isColimit
    (CommRingCat.pushoutCoconeIsColimit (Surface c) (Local.BaseRing c) (firstArcTensor c q))

#print axioms originalChart_arc_ring_pushout
#print axioms originalChart_completion_ring_pushout

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcTensorPushouts
