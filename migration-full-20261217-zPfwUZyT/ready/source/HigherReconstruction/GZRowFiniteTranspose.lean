import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! Coordinate products and genuine finitely supported test vectors.
No finiteness of the output product or of the cohomology is assumed. -/
noncomputable section
namespace HigherReconstruction.PCDual.RowFinite
open Finsupp

variable {k I J : Type*} [Field k]

def pair (x : I → k) : (I →₀ k) →ₗ[k] k :=
  Finsupp.lsum k fun i => x i • LinearMap.id

@[simp] theorem pair_single (x : I → k) (i : I) (a : k) :
    pair x (single i a) = a * x i := by
  rw [pair, lsum_single]
  simp [smul_eq_mul,mul_comm]

def transpose (rows : J → (I →₀ k)) : (J →₀ k) →ₗ[k] (I →₀ k) :=
  Finsupp.lsum k fun j =>
    { toFun := fun a => a • rows j
      map_add' := fun a b => add_smul a b (rows j)
      map_smul' := fun a b => mul_smul a b (rows j) }

@[simp] theorem transpose_single (rows : J → (I →₀ k)) (j : J) (a : k) :
    transpose rows (single j a) = a • rows j := by
  rw [transpose, lsum_single]
  rfl

def act (rows : J → (I →₀ k)) (x : I → k) : J → k := fun j => pair x (rows j)

theorem pairing (rows : J → (I →₀ k)) (x : I → k) :
    pair (act rows x) = (pair x).comp (transpose rows) := by
  ext j
  change pair (act rows x) (single j 1) = pair x (transpose rows (single j 1))
  simp [act]

theorem basis_extension (f : (I →₀ k) →ₗ[k] k) :
    pair (fun i => f (single i 1)) = f := by
  ext i
  change pair (fun i => f (single i 1)) (single i 1) = f (single i 1)
  simp

theorem range_iff (rows : J → (I →₀ k)) (y : J → k) :
    y ∈ Set.range (act rows) ↔ ∀ t ∈ LinearMap.ker (transpose rows), pair y t = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ t ht
    rw [pairing,LinearMap.comp_apply,LinearMap.mem_ker.mp ht,map_zero]
  · intro h
    let S := transpose rows
    let D : ((J →₀ k) ⧸ LinearMap.ker S) →ₗ[k] k :=
      (LinearMap.ker S).liftQ (pair y) (fun z hz => LinearMap.mem_ker.mpr (h z hz))
    let F : LinearMap.range S →ₗ[k] k :=
      D.comp S.quotKerEquivRange.symm.toLinearMap
    obtain ⟨g,hg⟩ := F.exists_extend
    refine ⟨fun i => g (single i 1),?_⟩
    funext j
    change pair (fun i => g (single i 1)) (rows j) = y j
    rw [basis_extension]
    have ej : g (S (single j 1)) = y j := by
      let a := S.quotKerEquivRange ((LinearMap.ker S).mkQ (single j 1))
      have ha : (a : I →₀ k) = S (single j 1) := rfl
      rw [← ha]
      have hga : g (a : I →₀ k) = F a := LinearMap.congr_fun hg a
      rw [hga]
      change D (S.quotKerEquivRange.symm a) = y j
      rw [LinearEquiv.symm_apply_apply]
      change pair y (single j 1) = y j
      simp
    simpa [S] using ej

#print axioms pairing
#print axioms range_iff
end HigherReconstruction.PCDual.RowFinite
