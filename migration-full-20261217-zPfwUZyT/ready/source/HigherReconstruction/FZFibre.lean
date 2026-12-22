import HigherReconstruction.FYDisk
import HigherReconstruction.FZResidue

/-!
# The literal t=0 scalar specialization of the completed D₅ algebra
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 2100000

namespace Fibre

def residue (K : Type u) [Field K] : Algebra (Base K) K :=
  (PowerSeries.constantCoeff : Base K →+* K).toAlgebra

attribute [local instance] residue

theorem constant_ker (r : Base K) :
    algebraMap (Base K) K r = 0 ↔ r ∈ ideal K := by
  change PowerSeries.constantCoeff r = 0 ↔ _
  rw [ideal,Ideal.mem_span_singleton,t,PowerSeries.X_dvd_iff]

theorem vanishes (c : K) (i : V) :
    algebraMap (Base K) K (Weyl.diskArc c i) = (0 : Weyl.Vec K) i :=
  (constant_ker _).mpr (low_arc c i)

abbrev Spec (c : K) := K ⊗[Base K] Disk.Quot c

def arrows (c : K) : Diagram (0 : Weyl.Vec K) (Spec c) :=
  specialize (vanishes c) (diagram (ideal K) (Weyl.diskArc c))

theorem presented (c : K) : Presented (arrows c) :=
  (disk_ordinary c).specialized (vanishes c)

def proj (c : K) : Disk.Quot c →ₐ[K] Spec c where
  toRingHom := (inc (Base K) K (Disk.Quot c)).toRingHom
  commutes' r := by
    change inc (Base K) K (Disk.Quot c) (algebraMap (Base K) (Disk.Quot c) (PowerSeries.C r)) = _
    rw [AlgHom.commutes,IsScalarTower.algebraMap_apply (Base K) K]
    change algebraMap K (Spec c) (PowerSeries.constantCoeff (PowerSeries.C r)) = _
    rw [PowerSeries.constantCoeff_C]

theorem onto (c : K) : Function.Surjective (proj c) :=
  inc_onto (B:=Disk.Quot c) (S:=Base K) (P:=K) PowerSeries.C PowerSeries.constantCoeff_C

theorem ker (c : K) (x : Disk.Quot c) : proj c x = 0 ↔ ∃ y : Disk.Quot c, x = (Disk.t : Base K) • y :=
  (inc_zero (S:=Base K) (P:=K) PowerSeries.C PowerSeries.constantCoeff_C constant_ker x).trans
    (single_scalar (Disk.t : Base K) x)

end Fibre
#print axioms Fibre.presented
#print axioms Fibre.onto
#print axioms Fibre.ker
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

