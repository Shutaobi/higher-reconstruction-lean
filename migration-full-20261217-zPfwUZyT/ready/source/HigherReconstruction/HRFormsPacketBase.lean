import HigherReconstruction.HRFormsPackWords
import HigherReconstruction.HRFormsPacking

/-! Positive signed Taylor packets: the single-cut factor and tensor sign. -/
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
set_option Elab.async false
variable (T : Series P W) (u : List (ZeroSeed k I W n))

theorem eval_pos_fn (z : Fin r → ZeroSeed k I W n) :
    eval T (base (List.ofFn z)) ∈ Pos P .even (W:ℤ) (-(extD (List.ofFn z):ℤ)+1) := by
  rw [← D_base,base,List.map_ofFn,D_fn]
  cases r with
  | zero => simp [eval,T.zero]
  | succ r =>
    exact (positive T (positions z) (Nat.succ_pos r) (fun i => (z i).v)).property

theorem eval_pos : eval T (base u) ∈ Pos P .even (W:ℤ) (-(extD u:ℤ)+1) := by
  simpa only [List.ofFn_get] using eval_pos_fn T u.get

variable [CharZero k]
def packed (m : ℕ) : (hochOps P W).ZL m n (extD u) :=
  view P W m n (-(extD u:ℤ)+1) (value u T)

theorem pack_put (m : ℕ) :
    pack T m u = (hochOps P W).put m n (extD u) (packed T u m) := by
  funext a
  by_cases h : extD u = a
  · subst a
    rw [Ops.put_hit,pack,if_pos rfl]
    rfl
  · rw [Ops.put_miss _ _ (Ne.symm h),pack,if_neg h]

theorem regrade_view {d e : ℤ} (h : d=e) (z : Arrays P ⊗[k] Forms k n) :
    (hochOps P W).regrade m n h (view P W m n d z) = view P W m n e z := by
  subst e; rfl


#print axioms regrade_view

omit [CharZero k] [Fintype I] in
theorem signed_pair {X Y Z : Type} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    (q e i j : ℤ) (F : X →ₗ[k] Y →ₗ[k] Z)
    (x : X) (y : Y) (a b : Forms k n) :
    rawBinary n q e F (Weight.χ k i • (x ⊗ₜ[k] a)) (Weight.χ k j • (y ⊗ₜ[k] b)) =
      Weight.χ k (i+j+e*q) • (F x y ⊗ₜ[k] (a*b)) := by
  rw [map_smul (rawBinary n q e F) (Weight.χ k i) (x ⊗ₜ[k] a),
    LinearMap.smul_apply,map_smul,rawBinary_pure,
    ← mul_smul,← mul_smul,← Weight.sign_sum,← Weight.sign_sum]

theorem packed_value (m : ℕ) :
    packed T u m = Weight.χ k (block (fe u)) •
      (observe P W m (-(extD u:ℤ)+1) (eval T (base u)) ⊗ₜ[k] prod u) := by
  rw [packed,view,value,map_smul,LinearMap.rTensor_tmul]

#print axioms signed_pair
#print axioms packed_value
#print axioms eval_pos
#print axioms pack_put
end Pieces
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
