import HigherReconstruction.CompletedBarAdicTower
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace HigherReconstruction.CompletedBarFiniteModuleJets
open HigherReconstruction.CompletedBarAdicTower
universe u
variable (k R N : Type u) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
  (I : Ideal R)

def moduleReduction (n : ℕ) :
    N →ₛₗ[Ideal.Quotient.mk (I ^ n)] ModuleQuot R N I n where
  toFun := (ModulePower R N I n).mkQ
  map_add' := (ModulePower R N I n).mkQ.map_add
  map_smul' r x := (Module.Quotient.mk_smul_mk (M:=N) (I:=I^n) r x).symm

theorem finite_module_quotient [Module.Finite R N] (n : ℕ) :
    Module.Finite (RingQuot R I n) (ModuleQuot R N I n) := by
  letI : RingHomSurjective (Ideal.Quotient.mk (I ^ n)) :=
    ⟨Ideal.Quotient.mk_surjective⟩
  exact Module.Finite.of_surjective (moduleReduction R N I n) (ModulePower R N I n).mkQ_surjective

theorem finite_dimensional_module_quotient [Module.Finite R N] (n : ℕ)
    [FiniteDimensional k (RingQuot R I n)] :
    FiniteDimensional k (ModuleQuot R N I n) := by
  letI := finite_module_quotient R N I n
  exact Module.Finite.trans (RingQuot R I n) (ModuleQuot R N I n)

#print axioms moduleReduction
#print axioms finite_module_quotient
#print axioms finite_dimensional_module_quotient
end HigherReconstruction.CompletedBarFiniteModuleJets
