import HigherReconstruction.GZMarkedSource

/-! The target change actually used by the original marked path is
identity transport at its own literal `P.target`. This does not
identify an arbitrary Ginzburg realization or append any map. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open CompletedFiltration CompletedQuotient CompletedGinzburg Moser
open Ordinary Unbounded Joint PCTensor PCTensor.Words
open scoped Classical
universe u
variable {k I J : Type u} [Field k] [Fintype J]
    {q : GradedQuiver I J} {e : I} {W : Series k J}
    {R Λ : Type u} [CommRing R] [Algebra k R]
    [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R Λ]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
variable (R) (X : HigherReconstruction.HAdjoin.Data k Λ) {T : PC k}
    (P : Presentation q e T W)

theorem originalMarkedTarget_literal_transport
    (hc : Function.Bijective (scalar R X))
    (f : (Raw.forget (Canonical.start R X)).data.Hom (Raw.forget T).data) :
    marked_target R X P hc f =
      (show DG.Zigzag (Source.dg X) P.target.dg from
        Canonical.bridge R X hc (backwardMarked R X f) P.chart.model) := by
  have h : P.deleted_eq P.target =
      (rfl : (Surviving.deleted P.chart.model).dg = P.target.dg) :=
    Subsingleton.elim _ _
  unfold marked_target bridge
  first
  | rfl
  | rw [h] <;> rfl

#print axioms originalMarkedTarget_literal_transport
end HigherReconstruction.PCDual.GZ
end
