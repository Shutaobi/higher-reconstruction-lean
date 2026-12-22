import HROriginalKMOriginalArcTensorPushouts

/-!
A real ring map over the original affine contraction target induces
the exact maps between the two chart tensors, and the first induced
map respects the actual affine target of the arc.  This sets up
the same overlap maps after both actual base changes.
-/

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartFunctor

open GenericDoubleRoot Weyl Singular HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMOriginalWireArcUniversalLift HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcTensorPushouts
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
universe u
variable {K : Type u} [Field K]
variable (c : K)
variable {E F : Type u} [CommRing E] [CommRing F]
variable (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E)
variable (q' : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* F)
variable (a : E →+* F) (ha : a.comp q = q')

def originalChart_firstArcMap : firstArcTensor c q →+* firstArcTensor c q' := by
  letI : Algebra (OriginalParameters K) (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra (OriginalParameters K) E := originalWireArcChartAlgebra q
  letI : Algebra (OriginalParameters K) F := originalWireArcChartAlgebra q'
  let aB : E →ₐ[OriginalParameters K] F :=
    ⟨a, fun b => DFunLike.congr_fun ha (originalBToSurface K b)⟩
  exact (Algebra.TensorProduct.map (AlgHom.id (OriginalParameters K) (Base K)) aB).toRingHom

theorem originalChart_firstArcMap_reads_base (b : Base K) :
    originalChart_firstArcMap c q q' a ha (diskToFirstArcTensor c q b) = diskToFirstArcTensor c q' b := by
  letI : Algebra (OriginalParameters K) (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra (OriginalParameters K) E := originalWireArcChartAlgebra q
  letI : Algebra (OriginalParameters K) F := originalWireArcChartAlgebra q'
  let aB : E →ₐ[OriginalParameters K] F :=
    ⟨a, fun v => DFunLike.congr_fun ha (originalBToSurface K v)⟩
  change Algebra.TensorProduct.map (AlgHom.id (OriginalParameters K) (Base K)) aB
      (b ⊗ₜ[OriginalParameters K] (1 : E)) =
    b ⊗ₜ[OriginalParameters K] (1 : F)
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

theorem originalChart_firstArcMap_reads_chart (e : E) :
    originalChart_firstArcMap c q q' a ha (chartToFirstArcTensor c q e) = chartToFirstArcTensor c q' (a e) := by
  letI : Algebra (OriginalParameters K) (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra (OriginalParameters K) E := originalWireArcChartAlgebra q
  letI : Algebra (OriginalParameters K) F := originalWireArcChartAlgebra q'
  let aB : E →ₐ[OriginalParameters K] F :=
    ⟨a, fun b => DFunLike.congr_fun ha (originalBToSurface K b)⟩
  change Algebra.TensorProduct.map (AlgHom.id (OriginalParameters K) (Base K)) aB
      ((1 : Base K) ⊗ₜ[OriginalParameters K] e) =
    (1 : Base K) ⊗ₜ[OriginalParameters K] aB e
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

variable (i : K) (hi : i ^ 2 = -1)

theorem originalChart_firstArcMap_over_actual_target :
    (originalChart_firstArcMap c q q' a ha).comp (affineTargetToFirstArc c q i hi) =
      affineTargetToFirstArc c q' i hi := by
  apply wireArcLift_unique c i hi
  · rw [RingHom.comp_assoc, affineTargetToFirstArc_reads_disk, affineTargetToFirstArc_reads_disk]
    exact RingHom.ext (originalChart_firstArcMap_reads_base c q q' a ha)
  · rw [RingHom.comp_assoc, affineTargetToFirstArc_reads_wire, affineTargetToFirstArc_reads_wire]
    apply RingHom.ext
    intro x
    change originalChart_firstArcMap c q q' a ha (chartToFirstArcTensor c q (q x)) = chartToFirstArcTensor c q' (q' x)
    rw [originalChart_firstArcMap_reads_chart]
    exact congrArg (chartToFirstArcTensor c q') (DFunLike.congr_fun ha x)

variable [CharZero K]

private theorem secondArcMap_commutes :
    CommRingCat.ofHom (morphism c) ≫ CommRingCat.ofHom (completedTargetToSecondArcTensor c q' i hi) =
      CommRingCat.ofHom (affineTargetToFirstArc c q i hi) ≫
        CommRingCat.ofHom ((firstArcToSecondArcTensor c q' i hi).comp (originalChart_firstArcMap c q q' a ha)) := by
  have h : (completedTargetToSecondArcTensor c q' i hi).comp (morphism c) =
      ((firstArcToSecondArcTensor c q' i hi).comp (originalChart_firstArcMap c q q' a ha)).comp
        (affineTargetToFirstArc c q i hi) := by
    rw [RingHom.comp_assoc, originalChart_firstArcMap_over_actual_target, completedTargetAndChart_agree]
  exact congrArg CommRingCat.ofHom h

def originalChart_secondArcMap :
    secondCompletedArcTensor c q i hi →+* secondCompletedArcTensor c q' i hi :=
  ((originalChart_completion_ring_pushout c q i hi).desc
    (CommRingCat.ofHom (completedTargetToSecondArcTensor c q' i hi))
    (CommRingCat.ofHom ((firstArcToSecondArcTensor c q' i hi).comp (originalChart_firstArcMap c q q' a ha)))
    (secondArcMap_commutes c q q' a ha i hi)).hom

theorem originalChart_secondArcMap_reads_completed_target (b : Local.BaseRing c) :
    originalChart_secondArcMap c q q' a ha i hi (completedTargetToSecondArcTensor c q i hi b) =
      completedTargetToSecondArcTensor c q' i hi b :=
  DFunLike.congr_fun (congrArg (fun f => f.hom) ((originalChart_completion_ring_pushout c q i hi).inl_desc
    (CommRingCat.ofHom (completedTargetToSecondArcTensor c q' i hi))
    (CommRingCat.ofHom ((firstArcToSecondArcTensor c q' i hi).comp (originalChart_firstArcMap c q q' a ha)))
    (secondArcMap_commutes c q q' a ha i hi))) b

theorem originalChart_secondArcMap_reads_first_chart (b : firstArcTensor c q) :
    originalChart_secondArcMap c q q' a ha i hi (firstArcToSecondArcTensor c q i hi b) =
      firstArcToSecondArcTensor c q' i hi (originalChart_firstArcMap c q q' a ha b) :=
  DFunLike.congr_fun (congrArg (fun f => f.hom) ((originalChart_completion_ring_pushout c q i hi).inr_desc
    (CommRingCat.ofHom (completedTargetToSecondArcTensor c q' i hi))
    (CommRingCat.ofHom ((firstArcToSecondArcTensor c q' i hi).comp (originalChart_firstArcMap c q q' a ha)))
    (secondArcMap_commutes c q q' a ha i hi))) b

#print axioms originalChart_firstArcMap_reads_base
#print axioms originalChart_firstArcMap_reads_chart
#print axioms originalChart_firstArcMap_over_actual_target
#print axioms originalChart_secondArcMap
#print axioms originalChart_secondArcMap_reads_completed_target
#print axioms originalChart_secondArcMap_reads_first_chart

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartFunctor
