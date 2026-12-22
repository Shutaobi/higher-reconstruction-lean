import HigherReconstruction.DiagonalCoinductionUnit
import HigherReconstruction.DiagonalInjectivePost

/-!
# The RHom restriction theorem for arbitrary change of dg algebras

The chain map here is exactly restriction followed by the chosen
K-injective resolution of the restricted target. Its factorization through
coinduction removes an external hypothesis from the absolute comparison.
-/
namespace HigherReconstruction.DiagonalDGA
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
open DiagonalClasses DiagonalAction
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R] {n q t r s : ℤ}
variable {φ : k →+* R} {A : Algebra.{u,w} k} {L : Algebra.{v,w} R}
namespace Morphism
variable (α : Morphism φ A L)

variable (M : ModuleR L.source) {J : ModuleR L.source} (U : Resolution (α.res J))

theorem adjoint_unit (n : ℤ) (x : (maps M J).X n) :
    (α.adjoint U.J M).app n ((postLinear M (α.derivedUnit U)).app n x) =
      (α.derived M U).app n x := by
  apply graded_ext
  intro X q t e a
  cases X
  rw [adjoint_eq,postLinear_eq,derived_apply,times_at _ _ _ _ e e,times_at _ _ _ _ e e]
  have h := α.triangle U t (x.val () q t ⟨e⟩ a)
  change (α.readOne U.J).app t (((α.derivedUnit U).atObj ()).app t (x.val () q t ⟨e⟩ a)) = _ at h
  rw [readOne_eq] at h
  exact h

theorem derived_quasi (h : Quasi α.f) (hj : KInjective J) :
    Quasi (α.derived M U) := by
  have hq := postLinear_quasi M (α.derivedUnit U) (α.derivedUnit_quasi U h)
    hj (α.coind_injective U.J U.localizes)
  exact ((α.adjoint_quasi U.J M).comp ((narrow_quasi φ _).mpr hq)).congr
    (α.adjoint_unit M U)

end Morphism

theorem rhomRestriction (φ : k →+* R) : RHomRestriction.{u,v,w} φ :=
  fun α h M _ hj U => α.derived_quasi M U h hj

#print axioms Morphism.adjoint_unit
#print axioms Morphism.derived_quasi
#print axioms rhomRestriction
end
end HigherReconstruction.DiagonalDGA
