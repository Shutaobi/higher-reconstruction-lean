import HigherReconstruction.DiagonalBRTVSYStalkFreeLineContraction31
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Pi

/-! Finite projectivity of a literal Coh module gives finite actual
R-linear line factorizations of its identity. This is not an assumption
about the normalized bar Hom or about an unrelated projective model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FreeLineBar31

open scoped BigOperators
open FreeLineContraction31 (freeLine)
universe u
variable (R : Type u) [CommRing R]
local notation "L" => freeLine R

private def lineIn31 {n : ℕ} (i : Fin n) : R →ₗ[R] (Fin n → R) :=
  LinearMap.pi fun j => if j = i then LinearMap.id else 0

private def lineOut31 {n : ℕ} (i : Fin n) : (Fin n → R) →ₗ[R] R :=
  LinearMap.proj i

private theorem lines_sum31 {n : ℕ} (x : Fin n → R) :
    (∑ i : Fin n, lineIn31 R i (lineOut31 R i x)) = x := by
  funext j
  rw [Finset.sum_apply]
  change (∑ i : Fin n, (if j = i then (LinearMap.id : R →ₗ[R] R) else 0) (x i)) = x j
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl, LinearMap.id_apply]
  · intro i _ h
    rw [if_neg (Ne.symm h), LinearMap.zero_apply]
  · intro h
    exact (h (Finset.mem_univ j)).elim

structure LineFactorization31 (M : Coh R) where
  size : ℕ
  inc : Fin size → (L.M →ₗ[R] M.M)
  out : Fin size → (M.M →ₗ[R] L.M)
  sum_id : (∑ i : Fin size, (inc i).comp (out i)) = LinearMap.id

theorem projective_line_factorization31 (M : Coh R) [Module.Projective R M.M] :
    Nonempty (LineFactorization31 R M) := by
  letI : Module.Finite R M.M := M.finite
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M.M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f (LinearMap.id : M.M →ₗ[R] M.M) hf
  refine ⟨⟨n, fun i => f.comp (lineIn31 R i), fun i => (lineOut31 R i).comp s, ?_⟩⟩
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply, LinearMap.id_apply]
  simp only [LinearMap.comp_apply]
  rw [← map_sum, lines_sum31]
  exact LinearMap.congr_fun hs x

#print axioms projective_line_factorization31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FreeLineBar31
end
