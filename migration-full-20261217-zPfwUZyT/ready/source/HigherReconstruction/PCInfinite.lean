import HigherReconstruction.PCJetLimit
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Negative control: replacing the finite module by a second infinite product

Over any field, give both copies of k^ℕ the product topology. The identity
matrix has compatible finite square truncations and hence is a genuine
completed tensor. Every ordinary tensor has all rows in a single finite
dimensional subspace. Thus the ordinary comparison is not surjective.
This is NOT the adic topology on a discrete infinite-dimensional module.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Infinite
open scoped TensorProduct
universe u
variable (k : Type u) [Field k]
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000
abbrev V := ℕ → k
abbrev Stage (n : ℕ) := Fin n → k

def chart : Chart k (V k) (Stage k) where
  cut n := LinearMap.pi fun i => LinearMap.proj i.val
  step n := LinearMap.pi fun i => LinearMap.proj i.castSucc
  onto n y := by
    refine ⟨fun i => if h : i < n then y ⟨i,h⟩ else 0,?_⟩
    funext i
    exact dif_pos i.isLt
  natural _ _ := rfl

def rows : V k ⊗[k] V k →ₗ[k] ℕ → V k :=
  TensorProduct.piScalarRightHom k k (V k) ℕ

theorem rows_tmul (x y : V k) (i : ℕ) : rows k (x ⊗ₜ[k] y) i = y i • x :=
  congrFun (TensorProduct.piScalarRightHom_tmul k k (V k) ℕ x y) i

theorem rows_small (z : V k ⊗[k] V k) :
    ∃ U : Submodule k (V k), U.FG ∧ ∀ i, rows k z i ∈ U := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨⊥,Submodule.fg_bot,fun i => by simp⟩
  | tmul x y =>
    refine ⟨Submodule.span k {x},Submodule.fg_span_singleton _,fun i => ?_⟩
    rw [rows_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))
  | add x y hx hy =>
    obtain ⟨U,hU,hx⟩ := hx
    obtain ⟨W,hW,hy⟩ := hy
    exact ⟨U ⊔ W,hU.sup hW,fun i => by
      rw [map_add,Pi.add_apply]; exact Submodule.add_mem_sup (hx i) (hy i)⟩

def block (n : ℕ) : Stage k n ⊗[k] Stage k n ≃ₗ[k] Fin n → Stage k n :=
  TensorProduct.piScalarRight k k (Stage k n) (Fin n)

theorem block_tmul (n : ℕ) (x y : Stage k n) (i : Fin n) :
    block k n (x ⊗ₜ[k] y) i = y i • x :=
  congrFun (TensorProduct.piScalarRightHom_tmul k k (Stage k n) (Fin n) x y) i

theorem block_down (n : ℕ) (z : Stage k (n+1) ⊗[k] Stage k (n+1)) (i j : Fin n) :
    block k n ((chart k).bond (chart k) n z) i j =
      block k (n+1) z i.castSucc j.castSucc := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero,Pi.zero_apply]
  | add _ _ hx hy => simp only [map_add,Pi.add_apply,hx,hy]
  | tmul x y => rw [Chart.bond,TensorProduct.map_tmul,block_tmul,block_tmul]; rfl

def matrices : Chart.TensorLimit (chart k) (chart k) :=
  ⟨fun n => (block k n).symm (fun i => Pi.single i 1),by
    intro n
    apply (block k n).injective
    funext i j
    rw [block_down,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    simp [Pi.single_apply]⟩

def identity : Completed (chart k).basis (chart k).basis :=
  ((chart k).limitEquiv (chart k)).symm (matrices k)

theorem block_rows (n : ℕ) (z : V k ⊗[k] V k) (i j : Fin n) :
    block k n (TensorProduct.map ((chart k).cut n) ((chart k).cut n) z) i j =
      rows k z i.val j.val := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero,Pi.zero_apply]
  | add _ _ hx hy => simp only [map_add,Pi.add_apply,hx,hy]
  | tmul x y => rw [TensorProduct.map_tmul,block_tmul,rows_tmul]; rfl

theorem all_rows {z : V k ⊗[k] V k}
    (h : canonical (chart k).basis (chart k).basis z = identity k) (i : ℕ) :
    rows k z i = Pi.single i 1 := by
  have he := congrArg ((chart k).limitEquiv (chart k)) h
  rw [identity,LinearEquiv.apply_symm_apply] at he
  funext j
  let n := max i j + 1
  let a : Fin n := ⟨i,Nat.lt_succ_of_le (le_max_left i j)⟩
  let b : Fin n := ⟨j,Nat.lt_succ_of_le (le_max_right i j)⟩
  change rows k z a.val b.val = (Pi.single i 1 : V k) j
  rw [← block_rows,← Chart.limitEquiv_canonical,he]
  change block k n ((block k n).symm (fun t => Pi.single t 1)) a b = _
  rw [LinearEquiv.apply_symm_apply]
  simp [Pi.single_apply,Fin.ext_iff,a,b]

theorem missing :
    identity k ∉ Set.range (canonical (chart k).basis (chart k).basis) := by
  rintro ⟨z,hz⟩
  obtain ⟨U,hU,hu⟩ := rows_small k z
  letI := Module.Finite.iff_fg.mpr hU
  let g : ℕ → U := fun i => ⟨rows k z i,hu i⟩
  have hg : LinearIndependent k g := by
    apply LinearIndependent.of_comp U.subtype
    have he : U.subtype ∘ g = fun i : ℕ => Pi.single i (1:k) := funext (all_rows k hz)
    rw [he]
    exact Pi.linearIndependent_single_one ℕ k
  exact @not_finite ℕ inferInstance hg.finite

theorem comparison_not_surjective :
    ¬ Function.Surjective (canonical (chart k).basis (chart k).basis) :=
  fun h => missing k (h (identity k))

#print axioms rows_small
#print axioms matrices
#print axioms all_rows
#print axioms comparison_not_surjective
end HigherReconstruction.PCTensor.Infinite

