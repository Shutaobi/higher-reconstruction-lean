import HigherReconstruction.DiagonalCoinductionCounit

/-! # The actual dg adjunction, including arbitrary homogeneous maps -/
namespace HigherReconstruction.DiagonalDGA
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
open DiagonalClasses DiagonalAction
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R] {n q t r s : ℤ}
variable {φ : k →+* R} {A : Algebra.{u,w} k} {L : Algebra.{v,w} R}
namespace Morphism
variable (α : Morphism φ A L)

variable (N : ModuleR A.source) (M : ModuleR L.source)

theorem adjoint_transpose (z : (maps (α.res M) N).X n) :
    (α.adjoint N M).app n (α.transpose z) = z := by
  apply graded_ext
  intro X q t e x
  cases X
  rw [adjoint_eq,transpose_eq,times_at _ _ _ _ _ (add_zero q),orbit_eq]
  exact congrArg (z.val () q t ⟨e⟩) (M.unital () q x)

theorem transpose_adjoint (w : (maps M (α.coind N)).X n) :
    α.transpose ((α.adjoint N M).app n w) = w := by
  apply graded_ext
  intro X q t e x
  cases X
  rw [transpose_eq]
  apply graded_ext
  intro Y r s h y
  cases Y
  rw [times_at _ _ _ _ _ rfl,orbit_eq,adjoint_eq]
  rw [w.property rfl e (show n+(q+r)=s by omega) h]
  change (α.coAction N t r s h y (w.val () q t ⟨e⟩ x)).val () 0 s ⟨add_zero s⟩ L.u = _
  rw [coAction_eq,times_at _ _ _ _ _ (add_zero r),orbit_eq]
  change (w.val () q t ⟨e⟩ x).val () r s ⟨h⟩ (L.m (add_zero r) y L.u) = _
  rw [(L.unit _).2]

theorem adjoint_bij (n : ℤ) : Function.Bijective ((α.adjoint N M).app n) :=
  ⟨Function.LeftInverse.injective (g:=α.transpose (M:=M) (N:=N) (n:=n))
      (α.transpose_adjoint N M),
    fun z => ⟨α.transpose z,α.adjoint_transpose N M z⟩⟩

theorem adjoint_quasi : Quasi (α.adjoint N M) :=
  DiagonalTriangle.bij_quasi _ _ (α.adjoint_bij N M)

#print axioms adjoint_bij
#print axioms adjoint_quasi
end Morphism
end
end HigherReconstruction.DiagonalDGA
