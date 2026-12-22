import HigherReconstruction.PDWeak
import Mathlib.Algebra.DirectSum.Module

/-!
# The grading on the discrete side of continuous duality

The *label* n here is the cohomological degree in the pseudocompact
complex, not its dual. Thus d on discrete test vectors lowers the
label. The usual cohomological degree on test vectors would be −n.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

open scoped DirectSum

structure Discrete (k V : Type u) [Field k] [AddCommGroup V] [Module k V] where
  C : ℤ → Submodule k V
  proj : ℤ → Module.End k V
  image : ∀ n x, proj n x ∈ C n
  onPiece : ∀ {m x}, x ∈ C m → ∀ n, proj n x = if m=n then x else 0
  cover : (⨆ n, C n) = ⊤
  nonpos : ∀ {n x}, 0 < n → x ∈ C n → x = 0
  d : Module.End k V
  sq : ∀ x, d (d x) = 0
  shift : ∀ {n x}, x ∈ C n → d x ∈ C (n-1)

namespace Discrete
variable (A : Discrete k V)

theorem generate (P : V → Prop) (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hi : ∀ n, ∀ x ∈ A.C n, P x) (v : V) : P v :=
  Submodule.iSup_induction A.C (motive:=P) (by rw [A.cover]; exact Submodule.mem_top) hi hz ha

theorem proj_same {i : ℤ} {v : V} (hv : v ∈ A.C i) : A.proj i v = v :=
  (A.onPiece hv _).trans (if_pos rfl)

theorem proj_ne {i j : ℤ} {v : V} (hv : v ∈ A.C i) (h : i ≠ j) : A.proj j v = 0 :=
  (A.onPiece hv _).trans (if_neg h)

theorem proj_d (n : ℤ) (x : V) : A.proj n (A.d x) = A.d (A.proj (n+1) x) := by
  refine A.generate (fun v => A.proj n (A.d v) = A.d (A.proj (n+1) v))
    (by simp only [map_zero]) (fun _ _ ha hb => by simp only [map_add,ha,hb]) ?_ x
  intro m v hv
  by_cases he : m = n+1
  · rw [A.proj_same (show v ∈ A.C (n+1) from he ▸ hv)]
    exact A.proj_same (by simpa [he] using A.shift hv)
  · rw [A.proj_ne (A.shift hv) (show m-1 ≠ n by omega),A.proj_ne hv he,map_zero]

theorem indep : iSupIndep A.C := by
  rw [iSupIndep_def]
  intro n
  apply Submodule.disjoint_def.mpr
  intro z hn hz
  have hk : (⨆ j, ⨆ (_ : j ≠ n), A.C j) ≤ LinearMap.ker (A.proj n) := by
    apply iSup_le; intro j
    apply iSup_le; intro hj x hx
    exact A.proj_ne hx hj
  exact (A.proj_same hn).symm.trans (hk hz)

theorem internal : DirectSum.IsInternal A.C :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top A.indep A.cover

def split : V ≃ₗ[k] ⨁ n, ↥(A.C n) :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap A.C) A.internal).symm

def assemble (l : ∀ n, A.C n →ₗ[k] W) : V →ₗ[k] W :=
  (DirectSum.toModule k ℤ W l).comp A.split.toLinearMap

theorem assemble_piece (l : ∀ n, A.C n →ₗ[k] W) (n : ℤ) (x : A.C n) :
    A.assemble l x.val = l n x := by
  have he : A.split x.val = DirectSum.lof k ℤ (fun j => ↥(A.C j)) n x := by
    apply A.split.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact (DirectSum.coeLinearMap_of A.C n x).symm
  change DirectSum.toModule k ℤ W l (A.split x.val) = _
  rw [he,DirectSum.toModule_lof]

def parity (k : Type u) [Field k] (n : ℤ) : k := (-1:k)^(-n).toNat

theorem parity_pred (k : Type u) [Field k] {n : ℤ} (hn : n ≤ 0) :
    parity k (n-1) = -parity k n := by
  simp only [parity,show (-(n-1)).toNat = (-n).toNat+1 by omega,pow_succ,mul_neg,mul_one]

theorem parity_add (k : Type u) [Field k] {m n : ℤ} (hm : m ≤ 0) (hn : n ≤ 0) :
    parity k (m+n) = parity k m * parity k n := by
  rw [parity,parity,parity,show (-(m+n)).toNat = (-m).toNat + (-n).toNat by omega,pow_add]

theorem parity_sq (k : Type u) [Field k] (n : ℤ) : parity k n * parity k n = 1 := by
  rw [parity,← mul_pow,neg_mul_neg,one_mul,one_pow]

def sign : Module.End k V := A.assemble (fun n => parity k n • (A.C n).subtype)

theorem sign_on {n : ℤ} {x : V} (h : x ∈ A.C n) : A.sign x = parity k n • x :=
  A.assemble_piece _ n ⟨x,h⟩

theorem sign_sq (x : V) : A.sign (A.sign x) = x := by
  refine A.generate (fun v => A.sign (A.sign v) = v) (by simp only [map_zero])
    (fun _ _ ha hb => by simp only [map_add,ha,hb]) ?_ x
  intro n v hv
  rw [A.sign_on hv,map_smul,A.sign_on hv,smul_smul,parity_sq,one_smul]

theorem sign_d (x : V) : A.sign (A.d x) = -A.d (A.sign x) := by
  refine A.generate (fun v => A.sign (A.d v) = -A.d (A.sign v))
    (by simp only [map_zero,neg_zero]) (fun _ _ ha hb => by simp only [map_add,ha,hb,neg_add]) ?_ x
  intro n v hv
  rcases le_or_gt n 0 with h|h
  · rw [A.sign_on (A.shift hv),parity_pred k h,A.sign_on hv,map_smul,neg_smul]
  · rw [A.nonpos h hv]; simp only [map_zero,neg_zero]

#print axioms proj_d
#print axioms internal
#print axioms assemble_piece
#print axioms sign_sq
#print axioms sign_d
end Discrete
end HigherReconstruction.PCDual
