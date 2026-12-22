import HigherReconstruction.HR67ActualMarkedModelFromHZero
import HigherReconstruction.GZMarkedSource

/-! The actual ordinary §6 target of the chosen marked H⁰ comparison.
The result remembers the supplied q, W, E and original free vertex.
The independent named-model zigzag supplies weakness of the chosen
coefficient arrow; it is not the zigzag used in the deletion. -/

noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedQuotient CompletedGinzburg Moser
open scoped Classical BigOperators

variable {k R M V : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [Fintype V] {N : V → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (a : M ≃ₗ[R] ∀ i, N i)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))

local notation "Λ" => Module.End R (R × M)
local notation "𝓂" => maximalIdeal R

/-- The algebraic Q of the original End ring maps by the checked
ordinary-completed bridge to the literal cut of this very E and W. -/
def originalMarkedOrdinaryCutPath
    (D : EndAugmented (k:=k) a) {J : Type} [Fintype J]
    (q : GradedQuiver (Option V) J) (W : Moser.Series k J)
    (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (normal : Normal q W)
    (hrev : ∀ j p, E.d (PCDual.GZ.Literal.single (q:=q) (q.dst j) [reverse j]) p = gradient q W j p)
    (htime : ∀ i p, E.d (PCDual.GZ.Literal.single (q:=q) i [time i]) p = bracket q k Finset.univ i p)
    (α : (hZeroAlgebra E).T ≃ₐ[k] Λ)
    (cont : @Continuous _ _ (JetQuotient.quotientTopology (boundariesZero E)) (adicBasis 𝓂 Λ).topology α)
    (marked : ∀ i, α ((boundariesZero E).mkQ (degreeProjection 0 (chart.values (vertex i)))) =
      D.i (Pi.single i 1))
    (model :
      letI := residueFinite res
      Raw.Zigzag (Raw.forget (Canonical.start R ((C R M).data k))) (Raw.forget (E.differential.pc none))) :
    DG.Zigzag (Source.dg ((C R M).data k))
      (PCDual.GZ.Literal.presentation none E W normal hrev htime).target.dg := by
  letI := residueFinite res
  let X := (C R M).data k
  let v : Option V → Λ := fun i => D.i (Pi.single i 1)
  let F := canonicalHZeroCoefficientArrow R X E v α cont marked D.free D.total
  have weak : CompletedFiltration.QuasiIso F.chain :=
    canonicalHZeroCoefficientArrow_quasiIso R X E v α cont marked D.free D.total model
  exact PCDual.GZ.marked_target R X
    (PCDual.GZ.Literal.presentation none E W normal hrev htime)
    (scalar_bijective k (C R M)) (F.raw weak)

#print axioms originalMarkedOrdinaryCutPath
end HigherReconstruction.FiniteQuotient.Recognition
end
