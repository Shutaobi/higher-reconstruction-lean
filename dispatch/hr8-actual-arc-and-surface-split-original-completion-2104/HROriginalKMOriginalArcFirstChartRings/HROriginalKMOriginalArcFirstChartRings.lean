import HROriginalKMOriginalWireArcUniversalLift
import HROriginalKMOriginalWireArcRingPushout

/-!
The two actual affine ring base changes in the prescribed order.
First tensor the unchanged original chart along the actual marked
arc. The affine contraction target then acts by its proved
coordinate lift, so the second tensor is over that *actual affine
target*, not over Cartan or the disk again.
-/

open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings

open GenericDoubleRoot Weyl Singular HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMOriginalWireArcUniversalLift KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
universe u
variable {K : Type u} [Field K]
variable (c : K)
variable {E : Type u} [CommRing E]
variable (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E)

def originalWireArcDiskAlgebra : Algebra (OriginalParameters K) (Base K) := (parameter c).toAlgebra
def originalWireArcChartAlgebra : Algebra (OriginalParameters K) E := (q.comp (originalBToSurface K)).toAlgebra

abbrev firstArcTensor : Type u :=
  letI : Algebra (OriginalParameters K) (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra (OriginalParameters K) E := originalWireArcChartAlgebra q
  (Base K) ⊗[OriginalParameters K] E

instance firstArcTensor_commRing : CommRing (firstArcTensor c q) := by
  letI : Algebra (OriginalParameters K) (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra (OriginalParameters K) E := originalWireArcChartAlgebra q
  exact inferInstanceAs (CommRing ((Base K) ⊗[OriginalParameters K] E))

def chartToFirstArcTensor : E →+* firstArcTensor c q := by
  letI : Algebra (OriginalParameters K) (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra (OriginalParameters K) E := originalWireArcChartAlgebra q
  exact (Algebra.TensorProduct.includeRight :
    E →ₐ[OriginalParameters K] (Base K) ⊗[OriginalParameters K] E).toRingHom

def diskToFirstArcTensor : Base K →+* firstArcTensor c q := by
  letI : Algebra (OriginalParameters K) (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra (OriginalParameters K) E := originalWireArcChartAlgebra q
  exact (Algebra.TensorProduct.includeLeft :
    Base K →ₐ[OriginalParameters K] (Base K) ⊗[OriginalParameters K] E).toRingHom

theorem wireAndDisk_agree_inFirstArc :
    ((chartToFirstArcTensor c q).comp q).comp (originalBToSurface K) =
      (diskToFirstArcTensor c q).comp (parameter c) := by
  letI : Algebra (OriginalParameters K) (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra (OriginalParameters K) E := originalWireArcChartAlgebra q
  apply RingHom.ext
  intro b
  change (1 : Base K) ⊗ₜ[OriginalParameters K] q (originalBToSurface K b) =
    parameter c b ⊗ₜ[OriginalParameters K] (1 : E)
  calc
    _ = (1 : Base K) ⊗ₜ[OriginalParameters K] (b • (1 : E)) :=
      congrArg (fun e : E => (1 : Base K) ⊗ₜ[OriginalParameters K] e)
        ((Algebra.smul_def b (1 : E)).trans (mul_one _)).symm
    _ = (b • (1 : Base K)) ⊗ₜ[OriginalParameters K] (1 : E) :=
      (TensorProduct.smul_tmul b (1 : Base K) (1 : E)).symm
    _ = _ := congrArg (fun a : Base K => a ⊗ₜ[OriginalParameters K] (1 : E))
      ((Algebra.smul_def b (1 : Base K)).trans (mul_one _))

variable (i : K) (hi : i ^ 2 = -1)

def affineTargetToFirstArc : Surface c →+* firstArcTensor c q :=
  wireArcLift ((chartToFirstArcTensor c q).comp q) (diskToFirstArcTensor c q) c
    (wireAndDisk_agree_inFirstArc c q) i hi

theorem affineTargetToFirstArc_reads_disk :
    (affineTargetToFirstArc c q i hi).comp (affineArcFromDisk c) = diskToFirstArcTensor c q :=
  wireArcLift_onDisk _ _ c (wireAndDisk_agree_inFirstArc c q) i hi

theorem affineTargetToFirstArc_reads_wire :
    (affineTargetToFirstArc c q i hi).comp (wireToAffineArc c i hi) = (chartToFirstArcTensor c q).comp q :=
  wireArcLift_onWire _ _ c (wireAndDisk_agree_inFirstArc c q) i hi

#print axioms wireAndDisk_agree_inFirstArc
#print axioms affineTargetToFirstArc_reads_disk
#print axioms affineTargetToFirstArc_reads_wire

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
