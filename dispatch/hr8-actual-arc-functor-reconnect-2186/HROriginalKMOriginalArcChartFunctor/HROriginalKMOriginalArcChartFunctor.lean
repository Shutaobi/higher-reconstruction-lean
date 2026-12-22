import HROriginalKMOriginalArcChartCompletedRings

/-!
A real ring map over the original affine contraction target induces
the exact maps between the two chart tensors, and the first induced
map respects the actual affine target of the arc.  This sets up
the same overlap maps after both actual base changes.
-/

open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartFunctor

open GenericDoubleRoot Weyl Singular HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMOriginalWireArcUniversalLift HROriginalKMOriginalArcChartCompletedRings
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
    rw [originalChart_firstArcMap_reads_chart, DFunLike.congr_fun ha x]

variable [CharZero K]

def originalChart_secondArcMap :
    secondCompletedArcTensor c q i hi →+* secondCompletedArcTensor c q' i hi := by
  letI : Algebra (Surface c) (firstArcTensor c q) := chartAffineContractionAlgebra c q i hi
  letI : Algebra (Surface c) (firstArcTensor c q') := chartAffineContractionAlgebra c q' i hi
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  let t : firstArcTensor c q →ₐ[Surface c] firstArcTensor c q' :=
    ⟨originalChart_firstArcMap c q q' a ha,
      fun b => DFunLike.congr_fun (originalChart_firstArcMap_over_actual_target c q q' a ha i hi) b⟩
  exact (Algebra.TensorProduct.map (AlgHom.id (Surface c) (Local.BaseRing c)) t).toRingHom

#print axioms originalChart_firstArcMap_reads_base
#print axioms originalChart_firstArcMap_reads_chart
#print axioms originalChart_firstArcMap_over_actual_target
#print axioms originalChart_secondArcMap

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartFunctor
