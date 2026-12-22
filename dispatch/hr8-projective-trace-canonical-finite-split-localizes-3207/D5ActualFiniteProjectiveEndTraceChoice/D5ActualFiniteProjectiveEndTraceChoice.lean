import D5ActualProjectiveEndTraceIndependence
import Mathlib.RingTheory.Finiteness.Projective

/-! A finite projective module has a finite free split presentation.
The resulting End trace pairing is independent of this presentation,
so no global freeness of the actual sections is required. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u v
variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

structure ActualFiniteRetract (R : Type u) (M : Type v)
    [CommRing R] [AddCommGroup M] [Module R M] where
  size : ℕ
  inclusion : M →ₗ[R] (Fin size → R)
  projection : (Fin size → R) →ₗ[R] M
  split : projection.comp inclusion = LinearMap.id

def actualChooseFiniteRetract (R : Type u) (M : Type v)
    [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    ActualFiniteRetract R M :=
  Classical.choice (by
    obtain ⟨n,p,i,_,_,h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
    exact ⟨⟨n,i,p,h⟩⟩)

namespace ActualFiniteRetract

def traceForm (P : ActualFiniteRetract R M) :
    Module.End R M ≃ₗ[R] Module.Dual R (Module.End R M) :=
  actualEndTracePairingOfFreeRetract P.inclusion P.projection P.split

theorem traceForm_independent (P Q : ActualFiniteRetract R M) (f g : Module.End R M) :
    P.traceForm f g = Q.traceForm f g :=
  actualEndTracePairingOfFreeRetract_independent
    P.inclusion P.projection P.split Q.inclusion Q.projection Q.split f g

theorem traceForm_reads (P : ActualFiniteRetract R M) (f g : Module.End R M) :
    P.traceForm f g =
      Matrix.trace (actualFreeEndMatrixEquiv (actualEndSandwich P.inclusion P.projection (g * f))) := by
  change actualEndTracePairingOfFreeRetract P.inclusion P.projection P.split f g = _
  rw [actualEndTracePairingOfFreeRetract_reads, actualEndSandwich_mul _ _ P.split, map_mul]

end ActualFiniteRetract

#print axioms actualChooseFiniteRetract
#print axioms ActualFiniteRetract.traceForm
#print axioms ActualFiniteRetract.traceForm_independent
#print axioms ActualFiniteRetract.traceForm_reads
end HigherReconstruction.D5ActualAffine
end
