import HigherReconstruction.DiagonalSelectedTwRescale
/-!
# On the actual ordinary parity matrices
Preserve the weight test and the signed differential, not just its
degree-zero specialization. The indices of every basis are unchanged.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.Lift
open MvPowerSeries FormalDiagonalHessian BRTV DiagonalWeights
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Z2
open scoped Classical
variable {k R I J : Type} [Field k] [CommRing R] [Algebra k R]
    {F : P k I} {G : P k J} {s : Fibre k R F} {t : Fibre k R G}
    (a : Lift s t)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 8000
variable {U V W : Type}

def arr (n : ℤ) : Matrix V U (P k I) →ₗ[k] Matrix V U (P k J) where
  toFun x := x.map (a.coefficient n)
  map_add' x y := Matrix.ext fun i j => map_add (a.coefficient n) (x i j) (y i j)
  map_smul' c x := Matrix.ext fun i j => (a.coefficient n).map_smul c (x i j)

theorem arr_eval (n : ℤ) (x : Matrix V U (P k I)) (i : V) (j : U) :
    a.arr n x i j = a.coefficient n (x i j) := rfl

theorem arr_mul [Fintype V] {n m p : ℤ} (h : n+m=p)
    (x : Matrix W V (P k I)) (y : Matrix V U (P k I)) :
    a.arr p (x*y) = a.arr n x * a.arr m y := by
  apply Matrix.ext
  intro i j
  rw [arr_eval,Matrix.mul_apply,Matrix.mul_apply,map_sum]
  exact Finset.sum_congr rfl (fun v _ => a.mul_coeff h _ _)

theorem arr_eye [DecidableEq V] :
    a.arr 0 (1 : Matrix V V (P k I)) = 1 := by
  apply Matrix.ext
  intro i j
  rw [arr_eval,Matrix.one_apply,Matrix.one_apply]
  split
  · rw [scales,map_one,zpow_zero,Units.val_one,one_mul]
  · exact map_zero _

theorem arr_second [DecidableEq V] :
    a.arr 2 (F • (1 : Matrix V V (P k I))) = G • (1 : Matrix V V (P k J)) := by
  apply Matrix.ext
  intro i j
  rw [arr_eval,Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.one_apply]
  split
  · simpa only [smul_eq_mul,mul_one] using a.two
  · rw [smul_zero,smul_zero,map_zero]

theorem arr_odd {n : ℤ} {v w : Z2.Shape} {x : Matrix w.idx v.idx (P k I)}
    (h : x ∈ v.entries w (P k I) n) : a.arr n x ∈ v.entries w (P k J) n := by
  intro i j r
  rw [arr_eval,h i j r,map_zero]

theorem arr_d {n : ℤ} (Y : Matrix V V (P k I)) (X : Matrix U U (P k I))
    [Fintype U] [Fintype V] (x : Matrix V U (P k I)) :
    a.arr (n+1) (Y*x - twist n (x*X)) =
      a.arr 1 Y * a.arr n x - twist n (a.arr n x * a.arr 1 X) := by
  rw [map_sub,twist_map,a.arr_mul (show 1+n=n+1 by omega),a.arr_mul (rfl : n+1=n+1)]

theorem arr_left (n : ℤ) (x : Matrix V U (P k I)) :
    a.back.arr n (a.arr n x) = x := by
  apply Matrix.ext
  intro i j
  rw [arr_eval,arr_eval,back_forward]

theorem arr_right (n : ℤ) (x : Matrix V U (P k J)) :
    a.arr n (a.back.arr n x) = x := by
  apply Matrix.ext
  intro i j
  rw [arr_eval,arr_eval,forward_back]

def factor (X : Factor (P k I) F) : Factor (P k J) G where
  size := X.size
  D := a.arr 1 X.D
  odd := a.arr_odd X.odd
  square := by rw [← a.arr_mul (show (1:ℤ)+1=2 from rfl),X.square,arr_second]

theorem factor_left (X : Factor (P k I) F) : a.back.factor (a.factor X) = X := by
  rcases X with ⟨s,x,h,q⟩
  simp only [factor,arr_left]

theorem factor_right (X : Factor (P k J) G) : a.factor (a.back.factor X) = X := by
  rcases X with ⟨s,x,h,q⟩
  simp only [factor,arr_right]

#print axioms arr
#print axioms arr_mul
#print axioms arr_d
#print axioms factor
#print axioms factor_left
#print axioms factor_right
end HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.Lift
end
