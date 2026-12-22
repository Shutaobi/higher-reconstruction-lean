import HigherReconstruction.XZTjurina

/-!
# Laurent divided differences for an actual reverse bar comparison

The ratio s=u_L/u_R is not specialized to 1.  For every integral m
we use its unique finite Laurent polynomial G(m)=(s^m−1)/(s−1).
The identity G(m+n)=G(m)+s^m G(n) is needed *before* augmentation.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

def transL (m : ℤ) : Laurent k →ₗ[k] Laurent k := lmapDomain k k (fun q : ℤ => q+m)
def transW (m : ℤ) : W k →ₗ[k] W k := Finsupp.mapRange.linearMap (transL m)
def transP (m : ℤ) : P k →ₗ[k] P k :=
  (transW m).prodMap ((transW m).prodMap ((transW m).prodMap (transW m)))

@[simp] theorem trans_single (m q : ℤ) (x : k) :
    transL m (single q x) = single (q+m) x := Finsupp.mapDomain_single
theorem transW_single (m : ℤ) (n : ℕ) (x : Laurent k) :
    transW m (single n x) = single n (transL m x) :=
  Finsupp.mapRange_single (hf := map_zero (transL m))
theorem transP_apply (m : ℤ) (x : P k) :
    transP m x = (transW m x.1, transW m x.2.1,transW m x.2.2.1, transW m x.2.2.2) := rfl

@[simp] theorem transL_zero (x : Laurent k) : transL 0 x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [hx,hy]
  | single _ _ => simp
@[simp] theorem transW_zero (x : W k) : transW 0 x = x := Finsupp.ext fun _ => transL_zero _
@[simp] theorem transP_zero (x : P k) : transP 0 x = x := by simp [transP_apply]

theorem transL_mul (m n : ℤ) (x : Laurent k) : transL m (transL n x) = transL (m+n) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | single q c => simp [add_assoc,add_comm n m]

theorem transW_mul (m n : ℤ) (x : W k) : transW m (transW n x) = transW (m+n) x :=
  Finsupp.ext fun _ => transL_mul m n _
theorem transP_mul (m n : ℤ) (x : P k) : transP m (transP n x) = transP (m+n) x := by
  simp [transP_apply,transW_mul]

theorem trans_diff (m : ℤ) (x : Laurent k) : diffS (transL m x) = transL m (diffS x) := by
  change transL 1 (transL m x) - transL m x = transL m (transL 1 x - x)
  rw [map_sub,transL_mul,transL_mul,add_comm m 1]

def gapL (m : ℤ) : Laurent k := Classical.choose (mono_difference m (1 : k))
theorem gapL_diff (m : ℤ) : diffS (gapL (k := k) m) = single m 1 - single 0 1 :=
  Classical.choose_spec (mono_difference m (1 : k))

@[simp] theorem gapL_zero : gapL (k := k) 0 = 0 := diffS_injective (by simp [gapL_diff])
@[simp] theorem gapL_one : gapL (k := k) 1 = single 0 1 := by
  apply diffS_injective; rw [gapL_diff,diffS_apply]; simp

theorem gapL_sum (m n : ℤ) :
    gapL (k := k) (m+n) = gapL m + transL m (gapL n) := by
  apply diffS_injective
  rw [map_add,trans_diff,gapL_diff,gapL_diff,gapL_diff,map_sub,trans_single,trans_single,
      zero_add, add_comm n m]
  abel

def gap (m : ℤ) (n : ℕ) : W k := single n (gapL m)
@[simp] theorem gap_zero (n : ℕ) : gap (k := k) 0 n = 0 := by simp [gap]
@[simp] theorem gap_one (n : ℕ) : gap (k := k) 1 n = cell n := by simp [gap,cell]
theorem gap_sum (i j : ℤ) (n : ℕ) :
    gap (k := k) (i+j) n = gap i n + transW i (gap j n) := by
  simp [gap,gapL_sum,transW_single,single_add]

theorem B_gap (i : ℤ) (n : ℕ) : B (gap (k := k) i n) = transW i (cell n) - cell n := by
  simp [gap,cell,gapL_diff,transW_single,single_sub]

@[simp] theorem lower_gap (i : ℤ) (n : ℕ) :
    lower k (gap (k := k) i (n+1)) = gap i n := by simp [gap]
@[simp] theorem lower_gap_zero (i : ℤ) : lower k (gap (k := k) i 0) = 0 := by simp [gap]
@[simp] theorem lower_cell (n : ℕ) : lower k (cell (k := k) (n+1)) = cell n := by simp [cell]

def actL (a j : ℤ) : P k →ₗ[k] P k :=
  if a%2=0 then transP (a/2) else (shiftE j + shiftA j).comp (transP (a/2))
def actR (a j : ℤ) : P k →ₗ[k] P k :=
  if a%2=0 then LinearMap.id else shiftE j

theorem actL_one (j : ℤ) (v : P k) : actL 1 j v = shiftE j v + shiftA j v := by
  simp [actL]
theorem actL_two (j : ℤ) (v : P k) : actL 2 j v = shiftS v := rfl

#print axioms gapL_sum
#print axioms B_gap
#print axioms actL_two
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
