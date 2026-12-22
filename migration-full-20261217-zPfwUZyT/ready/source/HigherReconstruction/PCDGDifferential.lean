import HigherReconstruction.PCDGFamily

/-!
# The differential and parity on the direct sum of the word pieces

The identities here hold for all finite sums of homogeneous elements.
Neither a completion in the h-adic direction nor a bounded weight
assumption on the whole algebra is used.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Family
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.PCTensor.Words
open scoped DirectSum
universe u
variable {k : Type u} [Field k] (S : Family k)

def shift : ∀ n, S.A n →ₗ[k] S.Total
  | 0 => 0
  | n+1 => (S.inc n).comp (S.d n)

def delta : S.Total →ₗ[k] S.Total := DirectSum.toModule k ℕ S.Total S.shift
def twist : S.Total →ₗ[k] S.Total :=
  DirectSum.toModule k ℕ S.Total (fun n => sign k n • S.inc n)

theorem delta_zero (x : S.A 0) : S.delta (S.inc 0 x) = 0 :=
  DirectSum.toModule_lof k (φ:=S.shift) 0 x

theorem delta_succ (n : ℕ) (x : S.A (n+1)) :
    S.delta (S.inc (n+1) x) = S.inc n (S.d n x) :=
  DirectSum.toModule_lof k (φ:=S.shift) (n+1) x

theorem twist_inc (n : ℕ) (x : S.A n) :
    S.twist (S.inc n x) = sign k n • S.inc n x :=
  DirectSum.toModule_lof k (φ:=fun m => sign k m • S.inc m) n x

theorem delta_sq (x : S.Total) : S.delta (S.delta x) = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add _ _ ha hb => simp only [map_add,ha,hb,zero_add]
  | of n x =>
    change S.delta (S.delta (S.inc n x)) = 0
    cases n with
    | zero => rw [delta_zero,map_zero]
    | succ n =>
      rw [delta_succ]
      cases n with
      | zero => rw [delta_zero]
      | succ n => rw [delta_succ,S.square,map_zero]

theorem twist_sq (x : S.Total) : S.twist (S.twist x) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add _ _ ha hb => simp only [map_add,ha,hb]
  | of n x =>
    change S.twist (S.twist (S.inc n x)) = _
    rw [twist_inc,map_smul,twist_inc,smul_smul,sign_sq,one_smul]
    rfl

theorem twist_mul (x y : S.Total) : S.twist (x*y) = S.twist x * S.twist y := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero,zero_mul]
  | add _ _ ha hb => simp only [add_mul,map_add,ha,hb]
  | of n x =>
    induction y using DirectSum.induction_on with
    | zero => simp only [map_zero,mul_zero]
    | add _ _ ha hb => simp only [mul_add,map_add,ha,hb]
    | of m y =>
      change S.twist (S.inc n x * S.inc m y) = S.twist (S.inc n x) * S.twist (S.inc m y)
      rw [inc_mul,twist_inc,twist_inc,twist_inc,smul_mul_assoc,mul_smul_comm,inc_mul,
        smul_smul,sign,sign,sign,pow_add]

def parity : S.Total →ₐ[k] S.Total :=
  AlgHom.ofLinearMap S.twist (by rw [← S.inc_unit,twist_inc,sign_zero,one_smul]) S.twist_mul

theorem parity_inc (n : ℕ) (x : S.A n) :
    S.parity (S.inc n x) = sign k n • S.inc n x := S.twist_inc n x

theorem graded (n m : ℕ) (x : S.A n) (y : S.A m) :
    S.delta (S.inc n x * S.inc m y) =
      S.delta (S.inc n x) * S.inc m y + S.parity (S.inc n x) * S.delta (S.inc m y) := by
  rw [inc_mul,parity_inc]
  cases n with
  | zero =>
    rw [delta_zero,zero_mul,zero_add (sign k 0 • S.inc 0 x * _),sign_zero,one_smul,
      ← S.inc_move (Nat.zero_add m) (S.op 0 m x y)]
    cases m with
    | zero => rw [delta_zero,delta_zero,mul_zero]
    | succ m => rw [delta_succ,S.dLeft,inc_move,delta_succ,inc_mul]
  | succ n =>
    cases m with
    | zero =>
      rw [delta_zero,mul_zero,add_zero (S.delta (S.inc (n+1) x) * _),delta_succ,delta_succ,
        inc_mul,S.dRight]
      rfl
    | succ m =>
      rw [← S.inc_move (product_index n m),delta_succ,S.dBoth,map_add,map_smul,
        inc_move,delta_succ,delta_succ,smul_mul_assoc,inc_mul,inc_mul]

theorem leibniz (x y : S.Total) :
    S.delta (x*y) = S.delta x * y + S.parity x * S.delta y := by
  induction x using DirectSum.induction_on with
  | zero => simp only [zero_mul,map_zero,zero_add]
  | add _ _ ha hb =>
    simp only [add_mul,map_add,ha,hb]
    exact add_add_add_comm _ _ _ _
  | of n x =>
    induction y using DirectSum.induction_on with
    | zero => simp only [mul_zero,map_zero,zero_add]
    | add _ _ ha hb =>
      simp only [mul_add,map_add,ha,hb]
      exact add_add_add_comm _ _ _ _
    | of m y => exact S.graded n m x y

#print axioms delta_sq
#print axioms twist_sq
#print axioms parity
#print axioms graded
#print axioms leibniz
end HigherReconstruction.PCTensor.Family
