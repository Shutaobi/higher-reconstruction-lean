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
open HROriginalKMOriginalWireArcUniversalLift UniversalSixth.HROriginalKMOriginalCartanBase
universe u
variable {K : Type u} [Field K]
variable (c : K)
variable {E : Type u} [CommRing E]
variable (q : UniversalSixth.HROriginalWireBase.Surface K →+* E)

local instance originalWireArcDiskAlgebra : Algebra (OriginalParameters K) (Base K) := (parameter c).toAlgebra
local instance originalWireArcChartAlgebra : Algebra (OriginalParameters K) E := (q.comp (originalBToSurface K)).toAlgebra

abbrev firstArcTensor : Type u := (Base K) ⊗[OriginalParameters K] E

def chartToFirstArcTensor : E →+* firstArcTensor c q :=
  (Algebra.TensorProduct.includeRight :
    E →ₐ[OriginalParameters K] (Base K) ⊗[OriginalParameters K] E).toRingHom

def diskToFirstArcTensor : Base K →+* firstArcTensor c q :=
  (Algebra.TensorProduct.includeLeft :
    Base K →ₐ[OriginalParameters K] (Base K) ⊗[OriginalParameters K] E).toRingHom

theorem wireAndDisk_agree_inFirstArc :
    ((chartToFirstArcTensor c q).comp q).comp (originalBToSurface K) =
      (diskToFirstArcTensor c q).comp (parameter c) := by
  apply RingHom.ext
  intro b
  change (1 : Base K) ⊗ₜ[OriginalParameters K] q (originalBToSurface K b) =
    parameter c b ⊗ₜ[OriginalParameters K] (1 : E)
  calc
    _ = (1 : Base K) ⊗ₜ[OriginalParameters K] (b • (1 : E)) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    _ = (b • (1 : Base K)) ⊗ₜ[OriginalParameters K] (1 : E) :=
      (TensorProduct.smul_tmul b (1 : Base K) (1 : E)).symm
    _ = _ := by
      rw [Algebra.smul_def, mul_one]
      rfl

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

variable [CharZero K]

local instance chartAffineContractionAlgebra : Algebra (Surface c) (firstArcTensor c q) :=
  (affineTargetToFirstArc c q i hi).toAlgebra

local instance completedOriginalTargetAlgebra : Algebra (Surface c) (Local.BaseRing c) :=
  (morphism c).toAlgebra

abbrev secondCompletedArcTensor : Type u := (Local.BaseRing c) ⊗[Surface c] firstArcTensor c q

def completedTargetToSecondArcTensor : Local.BaseRing c →+* secondCompletedArcTensor c q i hi :=
  (Algebra.TensorProduct.includeLeft :
    Local.BaseRing c →ₐ[Surface c] (Local.BaseRing c) ⊗[Surface c] firstArcTensor c q).toRingHom

def firstArcToSecondArcTensor : firstArcTensor c q →+* secondCompletedArcTensor c q i hi :=
  (Algebra.TensorProduct.includeRight :
    firstArcTensor c q →ₐ[Surface c] (Local.BaseRing c) ⊗[Surface c] firstArcTensor c q).toRingHom

theorem completedTargetAndChart_agree :
    (firstArcToSecondArcTensor c q i hi).comp (affineTargetToFirstArc c q i hi) =
      (completedTargetToSecondArcTensor c q i hi).comp (morphism c) := by
  apply RingHom.ext
  intro a
  change (1 : Local.BaseRing c) ⊗ₜ[Surface c] affineTargetToFirstArc c q i hi a =
      morphism c a ⊗ₜ[Surface c] (1 : firstArcTensor c q)
  calc
    _ = (1 : Local.BaseRing c) ⊗ₜ[Surface c] (a • (1 : firstArcTensor c q)) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    _ = (a • (1 : Local.BaseRing c)) ⊗ₜ[Surface c] (1 : firstArcTensor c q) :=
      (TensorProduct.smul_tmul a (1 : Local.BaseRing c) (1 : firstArcTensor c q)).symm
    _ = _ := by
      rw [Algebra.smul_def, mul_one]
      rfl

#print axioms wireAndDisk_agree_inFirstArc
#print axioms affineTargetToFirstArc_reads_disk
#print axioms affineTargetToFirstArc_reads_wire
#print axioms completedTargetAndChart_agree

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
