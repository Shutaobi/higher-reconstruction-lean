import HigherReconstruction.PeifferContactLayout

/-! # Extend a formal equivalence of residual disks and scale each retained axis -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries Axis.Residual Axis.Residual.Small
open scoped Classical
namespace Split
universe u
variable {k I J U V : Type u} [Field k] [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype U] [DecidableEq U] [Fintype V]
  (A : Split k I J) (B : Split k U V)
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200


def axis (k : Type*) [Field k] (i : Option U) : MvPowerSeries U k :=
  match i with
  | none => 0
  | some a => X a

omit [Fintype U] [DecidableEq U] in
theorem axis_zero (i : Option U) : constantCoeff (axis k i) = 0 := by
  cases i <;> simp [axis]

theorem quad_square : quadratic k A.o = axis k A.o ^ 2 := by
  cases A.o <;> simp [axis,quadratic,pow_two]

variable (p : J → Option V)
  (e : MvPowerSeries A.residual k ≃ₐ[k] MvPowerSeries B.residual k)
  (t : MvPowerSeries B.residual k)

def motion : MvPowerSeries I k →ₐ[k] MvPowerSeries U k :=
  A.blockMap (fun j => B.inc t * axis k ((p j).map B.y))
    (fun j => B.inc t * axis k ((p j).map B.w)) (B.inc t * axis k B.o)
    (B.inc.comp e.toAlgHom)
    (fun j => by rw [map_mul,axis_zero,mul_zero])
    (fun j => by rw [map_mul,axis_zero,mul_zero])
    (by rw [map_mul,axis_zero,mul_zero])

theorem motion_y (j : J) :
    A.motion B p e t (X (A.y j)) = B.inc t * axis k ((p j).map B.y) := by
  rw [motion,block_X,place_y]

theorem motion_w (j : J) :
    A.motion B p e t (X (A.w j)) = B.inc t * axis k ((p j).map B.w) := by
  rw [motion,block_X,place_w]

theorem motion_axis {i : I} (hi : some i=A.o) :
    A.motion B p e t (X i) = B.inc t * axis k B.o := by
  rw [motion,block_X,place_o _ _ _ _ _ hi]

theorem motion_odd (o : A.o.isSome = B.o.isSome) :
    A.motion B p e t (axis k A.o) = B.inc t * axis k B.o := by
  cases h : A.o with
  | none =>
    have q : B.o = none := by
      cases w : B.o with
      | none => rfl
      | some i => simp [h,w] at o
    have eq : axis k B.o = 0 := congrArg (axis k) q
    rw [eq,axis,map_zero,mul_zero]
  | some i => exact A.motion_axis B p e t h.symm

theorem motion_quad (o : A.o.isSome = B.o.isSome) :
    A.motion B p e t (quadratic k A.o) = B.inc (t^2) * quadratic k B.o := by
  rw [quad_square,quad_square,map_pow,motion_odd _ _ _ _ _ o,mul_pow,map_pow]

theorem motion_base (x : MvPowerSeries A.residual k) :
    A.motion B p e t (A.inc x) = B.inc (e x) :=
  A.block_residual _ _ _ _ _ _ _ x

#print axioms motion_quad
#print axioms motion_base
end Split
end HigherReconstruction.Characteristic.K.HExt.Polar

