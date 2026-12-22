import HigherReconstruction.GZEndMarkedModel
import HigherReconstruction.GZPotentialConvention

/-! # The §6.5 signed VdB edge on the original End, before deletion

Van den Bergh §10.3 uses the negative cyclic derivative on degree-zero
arrows. Apply the literal quotient bridge with the opposite potential,
without changing the differential, the named marked arrow to the original
End, its free vertex, or its positive commutator time rule. A single
weak edge on this very End suffices; the geometric CY/model provider
is not asserted here. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg Moser
open scoped Classical BigOperators

variable {k R M V : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [Fintype V] {N : V → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (a : M ≃ₗ[R] ∀ i, N i)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))

/-- This uses the supplied VdB arrow itself, not a second model zigzag
or an unspecified isomorphism after removing the free vertex. -/
def originalVdBNegativeDerivativeMarkedCutPath
    (D : EndAugmented (k:=k) a) {J : Type} [Fintype J]
    (q : GradedQuiver (Option V) J) (w : Moser.Series k J)
    (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (normal : Normal q w)
    (reverse_neg : ∀ j p, E.d (PCDual.GZ.Literal.single (q:=q) (q.dst j) [reverse j]) p =
      -gradient q w j p)
    (time_same : ∀ i p, E.d (PCDual.GZ.Literal.single (q:=q) i [time i]) p =
      bracket q k Finset.univ i p)
    (arrow : OriginalArrow R E (fun i => D.i (Pi.single i 1)))
    (weak :
      letI := residueFinite res
      QuasiIso ((arrow.zero ((C R M).data k) none D.free D.total).extend
        (start_single R ((C R M).data k))).chain) :
    DG.Zigzag (Source.dg ((C R M).data k))
      (PCDual.GZ.Literal.presentation none E (-w) (normal_neg normal)
        (fun j p => (reverse_neg j p).trans (gradient_neg w j p).symm) time_same).target.dg := by
  letI := residueFinite res
  let X := (C R M).data k
  let F := (arrow.zero X none D.free D.total).extend (start_single R X)
  have hweak : QuasiIso F.chain := weak
  exact PCDual.GZ.marked_target R X
    (PCDual.GZ.Literal.presentation none E (-w) (normal_neg normal)
      (fun j p => (reverse_neg j p).trans (gradient_neg w j p).symm) time_same)
    (scalar_bijective k (C R M)) (F.raw hweak)

#print axioms originalVdBNegativeDerivativeMarkedCutPath
end HigherReconstruction.FiniteQuotient.Recognition
end
