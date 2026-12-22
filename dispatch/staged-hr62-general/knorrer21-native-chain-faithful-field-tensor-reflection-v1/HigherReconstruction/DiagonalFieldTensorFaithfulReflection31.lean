import HigherReconstruction.DiagonalFieldTensorSplitReflection31
import HigherReconstruction.DiagonalKunnethProjection

/-! Faithful change by algebraic tensor with a field extension: the
same given native Chain is quasi if and only if its left tensor is.
The unit line is split only as a vector space; no projective resolution,
completion, category density or new chain-map construction enters. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched.FieldLeftTensor31
open DiagonalTower (Cochain Chain Quasi)
universe u
variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]

theorem leftTensorChain_quasi_iff_fieldExtension31 {C D : Cochain.{u,u} k} (f : Chain C D) :
    Quasi (leftTensorChain31 K f) ↔ Quasi f := by
  let j : k →ₗ[k] K := Algebra.linearMap k K
  have hj : Function.Injective j := (algebraMap k K).injective
  obtain ⟨ell,hell⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  have e : ell (algebraMap k K 1) = 1 := LinearMap.congr_fun hell (1:k)
  rw [map_one] at e
  exact leftTensorChain_quasi_iff_of_split31 K f ell 1 e

#print axioms leftTensorChain_quasi_iff_fieldExtension31
end HigherReconstruction.DiagonalEnriched.FieldLeftTensor31
end
