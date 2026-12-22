import HigherReconstruction.HHBarCharUpperProbe
import HigherReconstruction.DiagonalDGAClasses

/-! Act with an actual scalar identity nullhomotopy on a closed arrow in
the same original coefficient-linear end complex. Both the sign and the
boundary representative come from the actual Upper composition. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights DiagonalEnriched
open Characteristic.Upper (H Ar op op_d idP endDG)
open DiagonalClasses (cycles cls cls_eq cls_pick pick)
universe u
variable {A : Type u} [CommRing A] {p : FormalDiagonalHessian.Periodic A}

theorem nativeScalarIdentityBoundary_actsOnCycle21 (U : Probe A p) (n : ℤ)
    (a : A) (w : Ar U U (-1)) (hw : (H U U).d (-1) w = a • idP U)
    (z : cycles (H U U) (n+1)) :
    (H U U).d n (op (show (-1 : ℤ)+(n+1)=n by omega) w z.val) = a • z.val := by
  have hz : (H U U).d (n+1) z.val = 0 := z.property
  rw [op_d,hw,hz,map_zero,twist_zero,add_zero]
  let m : Ar U U 0 →ₗ[A] Ar U U (n+1) →ₗ[A] Ar U U (n+1) := op (zero_add (n+1))
  change m (a • idP U) z.val = _
  rw [m.map_smul]
  change a • m (idP U) z.val = _
  exact congrArg (fun t : Ar U U (n+1) => a • t) ((endDG U).unit z.val).1

theorem nativeScalarIdentityBoundary_killsClass21 (U : Probe A p) (n : ℤ)
    (a : A) (w : Ar U U (-1)) (hw : (H U U).d (-1) w = a • idP U)
    (c : DiagonalClasses.H (H U U) (n+1)) : a • c = 0 := by
  let D := H U U
  let z : cycles D (n+1) := pick D (n+1) c
  have hz : cls D (n+1) z = c := cls_pick c
  calc
    a • c = cls D (n+1) (a • z) := by rw [map_smul,hz]
    _ = cls D (n+1) (0 : cycles D (n+1)) := by
      apply (cls_eq _ _).mpr
      change a • z.val - (0 : D.X (n+1)) ∈ boundaries D (n+1)
      rw [sub_zero]
      exact (boundary_at (D:=D) (n:=n) _).mpr
        ⟨op (show (-1 : ℤ)+(n+1)=n by omega) w z.val,
          nativeScalarIdentityBoundary_actsOnCycle21 U n a w hw z⟩
    _ = 0 := map_zero _

#print axioms nativeScalarIdentityBoundary_actsOnCycle21
#print axioms nativeScalarIdentityBoundary_killsClass21

end HigherReconstruction.PointRecovery.Morita.Z2
end
