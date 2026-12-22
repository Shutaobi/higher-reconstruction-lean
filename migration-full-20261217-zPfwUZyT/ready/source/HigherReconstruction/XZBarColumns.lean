import HigherReconstruction.XZBarLevel

/-!
# Chain equations on all four finite columns
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

theorem comb_sub (r q : ℤ) (v w : Outer k) :
    comb r q (v-w) = comb r q v - comb r q w := by simp [comb]
theorem comb_add (r q : ℤ) (v w : Outer k) :
    comb r q (v+w) = comb r q v + comb r q w := by simp [comb]
theorem comb_Uop (r q : ℤ) (v : Outer k) :
    comb r q (Uop v) = Uop (comb r q v) := by
  simp only [comb,Uop_apply,map_sub,ort_ol,ort_mul,ol_mul,ort_ol,map_smul]
  simp [mu,gradedMul,sgn,add_comm (2:ℤ)]

@[simp] theorem Lev_zero (r : ℤ) (v : W k) :
    Lev r (fun _ => 0) v = 0 := by
  induction v using induction_W with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | smul _ _ h => simp [h]
  | base n q => simp [comb]

theorem diff_Lev (r : ℤ) (X : ℕ → Outer k) (x : W k) :
    barDiff (Lev r X x) = sgn k r • Lev r (fun n => barDiff (X n)) x := by
  induction x using induction_W with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h',smul_add]
  | smul c _ h => rw [map_smul,map_smul,map_smul,h,smul_comm]
  | base n q => rw [Lev_mon,Lev_mon,diff_comb]

def columnP (n : ℕ) : Outer k := inner (p n)
def columnH (n : ℕ) : Outer k := inner (h n)
def front (X : ℕ → Outer k) : ℕ → Outer k
  | 0 => 0
  | n+1 => X n

theorem Lev_front (r : ℤ) (X : ℕ → Outer k) (v : W k) :
    Lev r (front X) v = Lev r X (lower k v) := by
  induction v using induction_W with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | smul c _ h => simp only [map_smul,h]
  | base n q =>
    rw [Lev_mon]
    cases n with
    | zero => simp [front,mon,comb]
    | succ n =>
      have h : lower k (mon (k := k) (n+1) q) = mon n q := lower_single_succ _ _
      rw [h,Lev_mon,front]

theorem Lev_add (r : ℤ) (X Y : ℕ → Outer k) (v : W k) :
    Lev r (fun n => X n + Y n) v = Lev r X v + Lev r Y v := by
  induction v using induction_W with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']; abel
  | smul c _ h => simp only [map_smul,h,smul_add]
  | base n q => simp [comb_add]

theorem Lev_Uop (r : ℤ) (X : ℕ → Outer k) (v : W k) :
    Lev r (fun n => Uop (X n)) v = Lev (r+2) X (B v) := by
  rw [← Uop_Lev]
  induction v using induction_W with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | smul c _ h => simp only [map_smul,h]
  | base n q => simp [comb_Uop]

theorem Lev_neg (r : ℤ) (X : ℕ → Outer k) (v : W k) :
    Lev r (fun n => -X n) v = -Lev r X v := by
  induction v using induction_W with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h'];abel
  | smul c _ h => simp [h]
  | base n q => simp [comb]

theorem diff_inner (v : BW k) : barDiff (inner v) = dBar v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | single w c =>
    rw [show single w c = c • atom w by simp [atom,smul_single]];simp

theorem LR_inner (a : ℤ) (v : BW k) :
    ol a (inner v) - ort a (inner v) = left a v - right a v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp only [map_add,add_sub_add_comm,h,h']
  | single w c =>
    rw [show single w c = c • atom w by simp [atom,smul_single]];simp

theorem diff_columnP (n : ℕ) :
    barDiff (columnP (k := k) n) = front (fun i => Aop (columnP i)) n := by
  cases n with
  | zero => rw [columnP,diff_inner,shuffle_p_zero,front]
  | succ n => rw [columnP,diff_inner,shuffle_p_succ,front,Aop_apply,columnP,LR_inner]

theorem diff_columnH (n : ℕ) :
    barDiff (columnH (k := k) n) =
      Uop (columnP n) + front (fun i => Aop (columnH i)) n := by
  cases n with
  | zero => rw [columnH,diff_inner,shuffle_h_zero,front,Uop_apply,columnP,LR_inner,add_zero]
  | succ n => rw [columnH,diff_inner,shuffle_h_succ,front,Aop_apply,Uop_apply,
      columnP,columnH,LR_inner,LR_inner]

def AP (n : ℕ) : Outer k := Aop (columnP n)
def AH (n : ℕ) : Outer k := Aop (columnH n)

theorem diff_AP (n : ℕ) : barDiff (AP (k := k) n) = 0 := by
  cases n <;> simp [AP,diff_Aop,diff_columnP,front,Aop_sq]
theorem diff_AH (n : ℕ) : barDiff (AH (k := k) n) = -Uop (AP n) := by
  cases n <;> simp [AP,AH,diff_Aop,diff_columnH,front,Aop_sq,Aop_Uop]

theorem Dp (r : ℤ) (v : W k) :
    barDiff (Lev r columnP v) = sgn k r • Lev r AP (lower k v) := by
  rw [diff_Lev];simp only [diff_columnP,Lev_front]; rfl
theorem Dh (r : ℤ) (v : W k) :
    barDiff (Lev r columnH v) =
      sgn k r • (Lev (r+2) columnP (B v) + Lev r AH (lower k v)) := by
  rw [diff_Lev];simp only [diff_columnH,Lev_add,Lev_Uop,Lev_front]; rfl
theorem Dap (r : ℤ) (v : W k) : barDiff (Lev r AP v) = 0 := by
  rw [diff_Lev];simp only [diff_AP,Lev_zero,smul_zero]
theorem Dah (r : ℤ) (v : W k) :
    barDiff (Lev r AH v) = sgn k r • -Lev (r+2) AP (B v) := by
  rw [diff_Lev];simp only [diff_AH,Lev_neg,Lev_Uop]

#print axioms Dp
#print axioms Dh
#print axioms Dap
#print axioms Dah
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
