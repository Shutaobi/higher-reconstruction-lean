import HigherReconstruction.GZEndMarkedModel
import HigherReconstruction.PaperJoins.Sec075OriginalVdbActualZeroRestriction

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open IsLocalRing ResidueDual.Series Standard
open PCDual PCDual.Unbounded PCDual.Ordinary PCDual.Joint
open PCDual.GZ PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Moser
open scoped Classical

variable {k R M V : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  [Module.Finite R M] [IsNoetherianRing R] [IsLocalRing R]
  [IsAdicComplete (maximalIdeal R) R] [Fintype V]
  {N : V → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
  (a : M ≃ₗ[R] ∀ i, N i)
  (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))

set_option maxHeartbeats 2700000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 12000 in
/-- A single pre-deletion differential and the actual weak equivalence over
the original split vertex algebra. No second Ginzburg object or comparison
over a Jacobian algebra is used. -/
theorem literalOfOriginalMarkedVdB75
    (D : EndAugmented (k:=k) a) {J : Type} [Fintype J]
    (q : GradedQuiver (Option V) J) (W : Moser.Series k J)
    (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (normal : Normal q W)
    (hrev : ∀ j p, E.d (PCDual.GZ.Literal.single (q:=q) (q.dst j) [reverse j]) p =
      gradient q W j p)
    (htime : ∀ i p, E.d (PCDual.GZ.Literal.single (q:=q) i [time i]) p =
      bracket q k Finset.univ i p) :
    letI := residueFinite res
    let X := (C R M).data k
    let v : Option V → Module.End R (R × M) := fun i => D.i (Pi.single i 1)
    ∀ U : CoefficientArrow E none (Canonical.start R X),
      (∀ i, U.f (chart.values (vertex i)) = (Canonical.presentation R X).E (v i)) →
      QuasiIso U.chain → HasLiteralPresentation M res := by
  letI := residueFinite res
  let X := (C R M).data k
  let v : Option V → Module.End R (R × M) := fun i => D.i (Pi.single i 1)
  change ∀ U : CoefficientArrow E none (Canonical.start R X),
    (∀ i, U.f (chart.values (vertex i)) = (Canonical.presentation R X).E (v i)) →
    QuasiIso U.chain → HasLiteralPresentation M res
  intro U marks weakU
  obtain ⟨F, _, weakF⟩ := OriginalMarkedRead.restrictOriginalVdB75 (R:=R)
    X (none : Option V) E v D.free D.total U marks weakU
  have hD : HasMarkedModel a res D :=
    ⟨J, inferInstance, q, W, E, normal, hrev, htime, F, weakF⟩
  exact hD.literal a res

#print axioms literalOfOriginalMarkedVdB75
end HigherReconstruction.FiniteQuotient.Recognition
end
