import HigherReconstruction.DiagonalCoinductionAdjunction
import HigherReconstruction.DiagonalHolimInvariance

/-! # Coinduction preserves K-injectives via naturality of the dg adjunction -/
namespace HigherReconstruction.DiagonalDGA
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
open DiagonalClasses DiagonalAction
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R] {n q t r s : ℤ}
variable {φ : k →+* R} {A : Algebra.{u,w} k} {L : Algebra.{v,w} R}


def narrow (φ : k →+* R) {C D : Cochain.{v,w} R} (f : Chain C D) :
    Chain (DiagonalTensor.forget φ C) (DiagonalTensor.forget φ D) where
  app n := {
    toFun := f.app n
    map_add' := map_add _
    map_smul' c x := map_smul (f.app n) (φ c) (show C.X n from x) }
  comm := f.comm

theorem narrow_quasi (φ : k →+* R) {C D : Cochain.{v,w} R} (f : Chain C D) :
    Quasi (narrow φ f) ↔ Quasi f := ⟨fun h => ⟨h.lift,h.detect⟩,fun h => ⟨h.lift,h.detect⟩⟩

namespace Morphism
variable (α : Morphism φ A L) (N : ModuleR A.source)
variable {M P : ModuleR L.source}

theorem adjoint_before (i : Natural M P) (n : ℤ) (z : (maps P (α.coind N)).X n) :
    (before (α.resNat i) N).app n ((α.adjoint N P).app n z) =
    (α.adjoint N M).app n ((before i (α.coind N)).app n z) := by
  apply graded_ext
  intro X q t e x
  cases X
  rw [before_apply,adjoint_eq,adjoint_eq,before_apply]
  rfl

theorem coind_injective (hn : KInjective N) : KInjective (α.coind N) := by
  intro M P i hi
  apply (narrow_quasi φ _).mp
  refine (α.adjoint_quasi N M).cancel ?_
  exact ((hn _ _ (α.resNat i) (α.res_quasi hi)).comp
    (α.adjoint_quasi N P)).congr (α.adjoint_before N i)

#print axioms adjoint_before
#print axioms coind_injective
end Morphism
end
end HigherReconstruction.DiagonalDGA
