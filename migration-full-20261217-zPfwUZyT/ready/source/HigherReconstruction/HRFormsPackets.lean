import HigherReconstruction.HRFormsPacketBase

/-! ## Packet -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n r f : ℕ}
set_option maxHeartbeats 410000
set_option synthInstance.maxHeartbeats 95000
namespace Pieces
variable (T : Series P W) (u v : List (ZeroSeed k I W n))

variable [CharZero k]
theorem raw_out (m : ℕ) :
    rawBinary n (-(extD v:ℤ)) (extD u)
      ((hochOps P W).B (-(extD u:ℤ)) (-(extD v:ℤ)) m) (packed T u m) (packed T v m) =
    view P W m n ((-(extD u:ℤ)+1)+(-(extD v:ℤ)+1)) (out T u v) := by
  have hh (x y) :
      (hochOps P W).B (-(extD u:ℤ)) (-(extD v:ℤ)) m x y =
      Weight.χ k (-(extD u:ℤ)) •
        IntervalQuotient.b P .even (W:ℤ) (-(extD u:ℤ)+1) (-(extD v:ℤ)+1) m x y := rfl
  rw [packed_value,packed_value,signed_pair,hh,
    observe_b P W m _ _ _ _ (eval_pos T u) (eval_pos T v)]
  rw [out,outgoingCross,formSum_fe,lieSum_fe,view,map_smul,
    LinearMap.rTensor_tmul,Shift.post,D_base,D_base,map_smul]

theorem pack_pair (m f : ℕ) :
    (hochOps P W).quadraticCut m n f (pack T m u) (pack T m v) =
      if extD u + extD v = f then view P W m n (-(f:ℤ)+1+1) (out T u v) else 0 := by
  rw [pack_put,pack_put]
  split
  next h => rw [Ops.quadratic_hit _ _ _ h,raw_out,regrade_view]
  next h => exact Ops.quadratic_miss _ _ _ h

#print axioms raw_out
#print axioms pack_pair
end Pieces
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end

/-! ## Linear -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n r f : ℕ}
set_option maxHeartbeats 410000
set_option synthInstance.maxHeartbeats 95000
namespace Pieces
variable [CharZero k] (T : Series P W) (u : List (ZeroSeed k I W n))

theorem pack_hor (m f : ℕ) :
    (hochOps P W).horizontalCut m n f (pack T m u) =
      if extD u = f then view P W m n (-(f:ℤ)+1+1) (action T u) else 0 := by
  change (IntervalQuotient.d P .even (W:ℤ) (-(f:ℤ)+1) m).rTensor (Forms k n) (pack T m u f) = _
  rw [pack]
  split
  next h =>
    subst f
    simp only [view,value,action,D_base,map_smul,LinearMap.rTensor_tmul,
      observe_d P W m _ _ (eval_pos T u)]
  next _ => exact map_zero _


#print axioms pack_hor
theorem pack_vert (m f : ℕ) :
    (hochOps P W).verticalCut m n f (pack T m u) =
      if extD u + 1 = f then view P W m n (-(f:ℤ)+1+1)
        (HRForms.vertical k n (Arrays P) (-(extD u:ℤ)) (value u T)) else 0 := by
  cases f with
  | zero => simp [Ops.verticalCut]
  | succ a =>
    have h :
        (hochOps P W).verticalCut m n (a+1) (pack T m u) =
          (hochOps P W).regrade m n (show -(a:ℤ)+1 = -((a+1:ℕ):ℤ)+1+1 by omega)
            (HRForms.vertical k n (towerOut P W (-(a:ℤ)) m) (-(a:ℤ)) (pack T m u a)) := rfl
    rw [h,pack]
    by_cases q : extD u=a
    · subst a
      rw [if_pos rfl,if_pos rfl,← regrade_view (P:=P) (W:=W) (m:=m)
        (show -(extD u:ℤ)+1 = -((extD u+1:ℕ):ℤ)+1+1 by omega)]
      apply congrArg
      simp only [value,HRForms.vertical,view,map_smul,LinearMap.smul_apply,
        LinearMap.rTensor_tmul,LinearMap.lTensor_tmul]
    · rw [if_neg q,if_neg (by omega),map_zero,map_zero]

#print axioms pack_vert
end Pieces
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
