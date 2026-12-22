import HigherReconstruction.XZBarSquare

/-!
# Laurent levels of the forward comparison

Lev r X applies finite Laurent columns to an arbitrary homogeneous
family X via u_R^(floor(r/2)) s^q e_R^(r mod 2).  The formulas
are valid on every Laurent exponent q including negative exponents.
-/

noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

def Aop : Outer k →ₗ[k] Outer k := ol 1 - ort 1
def Uop : Outer k →ₗ[k] Outer k := ol 2 - ort 2

theorem Aop_apply (v : Outer k) : Aop v = ol 1 v - ort 1 v := rfl
theorem Uop_apply (v : Outer k) : Uop v = ol 2 v - ort 2 v := rfl

theorem Aop_sq (v : Outer k) : Aop (Aop v) = 0 := by
  simp [Aop_apply,map_sub,ort_ol,ol_mul,ort_mul,mu,gradedMul,sgn]

theorem Aop_ol (p : ℤ) (v : Outer k) :
    Aop (ol p v) = sgn k p • ol p (Aop v) := by
  rw [Aop_apply,Aop_apply,map_sub,ol_mul,ort_ol,ol_mul,smul_sub,one_mul]
  by_cases hp : p%2=0 <;> simp [sgn,mu,gradedMul,hp,add_comm p 1]

theorem Aop_ort (p : ℤ) (v : Outer k) :
    Aop (ort p v) = sgn k p • ort p (Aop v) := by
  rw [Aop_apply,Aop_apply,map_sub,ort_mul,ort_ol,ort_mul,smul_sub,mul_one,sgn_twice]
  by_cases hp : p%2=0 <;> simp [sgn,mu,gradedMul,hp,add_comm p 1]

theorem Aop_Uop (v : Outer k) : Aop (Uop v) = Uop (Aop v) := by
  simp [Uop_apply,Aop_ol,Aop_ort,sgn]
theorem diff_Aop (v : Outer k) : barDiff (Aop v) = -Aop (barDiff v) := by
  simp [Aop_apply,ol_diff,ort_diff,sgn,sub_eq_add_neg,add_comm]

def mon (n : ℕ) (q : ℤ) : W k := single n (single q 1)
theorem trans_mon (m : ℤ) (n : ℕ) (q : ℤ) :
    transW m (mon (k := k) n q) = mon n (q+m) := by simp [mon,transW_single]

@[elab_as_elim] theorem induction_W {motive : W k → Prop} (v : W k)
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (a : k) x, motive x → motive (a • x))
    (base : ∀ n q, motive (mon n q)) : motive v := by
  induction v using Finsupp.induction_linear with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | single n x =>
    induction x using Finsupp.induction_linear with
    | zero => simpa using zero
    | add y z hy hz => rw [single_add];exact add _ _ hy hz
    | single q c => simpa [mon,smul_single] using smul c _ (base n q)

def comb (r q : ℤ) (x : Outer k) : Outer k := ol (2*q) (ort (r-2*q) x)
def Lev (r : ℤ) (X : ℕ → Outer k) : W k →ₗ[k] Outer k :=
  Finsupp.lsum k (fun n => linearCombination k (fun q => comb r q (X n)))

@[simp] theorem Lev_mon (r : ℤ) (X : ℕ → Outer k) (n : ℕ) (q : ℤ) :
    Lev r X (mon n q) = comb r q (X n) := by simp [Lev,mon]
@[simp] theorem Lev_cell (r : ℤ) (X : ℕ → Outer k) (n : ℕ) :
    Lev r X (cell n) = ort r (X n) := by
  change Lev r X (mon n 0) = _
  simp [comb]

theorem even_twice (q : ℤ) : (2*q)%2=0 := by omega
theorem even_sub_twice (r q : ℤ) : (r-2*q)%2=0 ↔ r%2=0 := by omega

theorem ort_comb (a r q : ℤ) (v : Outer k) :
    ort a (comb r q v) = mu k a r • comb (r+a) q v := by
  rw [comb,ort_ol,ort_mul,comb,show a+(r-2*q)=r+a-2*q by omega]
  simp [sgn,mul_even,mu,gradedMul]; split <;> simp

theorem ol_comb (m r q : ℤ) (v : Outer k) :
    ol (2*m) (comb r q v) = comb (r+2*m) (q+m) v := by
  rw [comb,ol_mul,comb,show 2*m+2*q=2*(q+m) by omega,
    show r+2*m-2*(q+m)=r-2*q by omega]
  simp [mu,gradedMul]

theorem Aop_comb (r q : ℤ) (v : Outer k) :
    Aop (comb r q v) = sgn k r • comb r q (Aop v) := by
  simp [comb,Aop_ol,Aop_ort,sgn];split <;> simp

theorem diff_comb (r q : ℤ) (v : Outer k) :
    barDiff (comb r q v) = sgn k r • comb r q (barDiff v) := by
  simp [comb,ol_diff,ort_diff,sgn];split <;> simp

theorem ort_Lev (a r : ℤ) (X : ℕ → Outer k) (x : W k) :
    ort a (Lev r X x) = mu k a r • Lev (r+a) X x := by
  induction x using induction_W with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h',smul_add]
  | smul c _ h => rw [map_smul,map_smul,map_smul,h,smul_comm]
  | base n q => rw [Lev_mon,Lev_mon,ort_comb]

theorem ol_Lev (m r : ℤ) (X : ℕ → Outer k) (x : W k) :
    ol (2*m) (Lev r X x) = Lev (r+2*m) X (transW m x) := by
  induction x using induction_W with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | smul c _ h => simp only [map_smul,h]
  | base n q => rw [Lev_mon,trans_mon,Lev_mon,ol_comb]

theorem Aop_Lev (r : ℤ) (X : ℕ → Outer k) (x : W k) :
    Aop (Lev r X x) = sgn k r • Lev r (fun n => Aop (X n)) x := by
  induction x using induction_W with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h',smul_add]
  | smul c _ h => rw [map_smul,map_smul,map_smul,h,smul_comm]
  | base n q => rw [Lev_mon,Lev_mon,Aop_comb]

theorem Uop_Lev (r : ℤ) (X : ℕ → Outer k) (x : W k) :
    Uop (Lev r X x) = Lev (r+2) X (B x) := by
  have h : transW 1 x = S x := rfl
  rw [Uop_apply,show (2:ℤ)=2*1 by rfl,ol_Lev,ort_Lev,h,B_eq,map_sub]
  simp [mu,gradedMul]

#print axioms Aop_sq
#print axioms ort_Lev
#print axioms ol_Lev
#print axioms Aop_Lev
#print axioms Uop_Lev
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
