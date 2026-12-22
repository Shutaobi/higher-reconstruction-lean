import HigherReconstruction.DiagonalBRTVAdmitShift
import HigherReconstruction.DiagonalBRTVFreeHull
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000


open DiagonalTriangle
set_option maxRecDepth 3600

namespace Slice
variable {A : Type v} [CommRing A] (p : Periodic A) (φ : k →+* A)

/-- Every prescribed closed map admits the standard upper triangular
cone in finite free matrices. -/
theorem all_cones : (factors p φ).dg.Cones := by
  intro X V f
  let c : (factors p φ).dg.Test X V V :=
    ⟨f,0,0,by
      rw [map_zero]
      change _ = (factors p φ).dg.m (zero_add 0) 0 f.val
      rw [map_zero,LinearMap.zero_apply]⟩
  refine ⟨(FromTest.ext c).join,FromTest.standard c,?_,?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    apply LinearMap.ext
    intro t
    rfl
  · intro T
    exact ConeTransport.strictIso _ ((Regrade.up X).bijective φ (FromTest.ext c) T)

theorem all_shifts : (factors p φ).dg.Shifts := by
  intro V n
  let L := (factors p φ).dg
  let x : L.ZMap (V.shift n) V n := ⟨inShift V n,inShift_d V n⟩
  let y : L.ZMap V (V.shift n) (-n) := ⟨outShift V n,outShift_d V n⟩
  refine ⟨V.shift n,cls (L.hom _ _) _ x,cls (L.hom _ _) _ y,?_,?_⟩
  · rw [Table.comp_cls];rfl
  · rw [Table.comp_cls];rfl

theorem pre : (factors p φ).dg.Pretriangulated :=
  ⟨all_shifts p φ,all_cones p φ⟩

#print axioms all_cones
#print axioms all_shifts
#print axioms pre
end Slice
end HigherReconstruction.PointRecovery.Morita
end
