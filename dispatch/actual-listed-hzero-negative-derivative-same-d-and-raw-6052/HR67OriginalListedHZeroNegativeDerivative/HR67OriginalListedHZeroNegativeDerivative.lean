import HigherReconstruction.HR67OriginalMarkedListedApplication
import HigherReconstruction.GZPotentialConvention

/-! The signed literature input at the pre-deletion H⁰ boundary of
§7.8. It uses the same actual marked augmentation, differential,
completed H⁰-equivalence and literal comparison model throughout.
Only the potential is replaced by its negative. In particular this
does not construct the geometry or a weak map from the comparison
of the ordinary stable algebras. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open HigherReconstruction.PeifferBar.Adjoined
open CompletedQuotient CompletedGinzburg Moser
open scoped Classical BigOperators

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))

local notation "Λ" => Module.End R (R × M)
local notation "𝓂" => maximalIdeal R

/-- Convert the negative reverse-arrow rule at its literal coefficient
carrier. The marked H⁰ rule and pseudocompact comparison are *not*
transported to a new augmentation or a new model. -/
def OriginalSingleCurveHZeroInput.ofNegativeDerivative
    (D : EndAugmented (k:=k) a) {J : Type} [Fintype J]
    (q : GradedQuiver (Option Unit) J)
    (w : Moser.Series k J)
    (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (normal : Normal q w)
    (reverse_neg : ∀ j p, E.d (PCDual.GZ.Literal.single (q:=q) (q.dst j) [reverse j]) p =
      -gradient q w j p)
    (time_same : ∀ i p, E.d (PCDual.GZ.Literal.single (q:=q) i [time i]) p =
      bracket q k Finset.univ i p)
    (α : (hZeroAlgebra E).T ≃ₐ[k] Λ)
    (cont : @Continuous _ _ (JetQuotient.quotientTopology (boundariesZero E)) (adicBasis 𝓂 Λ).topology α)
    (marked : ∀ i, α ((boundariesZero E).mkQ (degreeProjection 0 (chart.values (vertex i)))) =
      D.i (Pi.single i 1))
    (model : letI := residueFinite res
      Raw.Zigzag (Raw.forget (Canonical.start R ((C R M).data k))) (Raw.forget (E.differential.pc none))) :
    OriginalSingleCurveHZeroInput a res D where
  J := J
  fin := inferInstance
  q := q
  W := -w
  E := E
  normal := normal_neg normal
  reverse_rule := fun j p => (reverse_neg j p).trans (gradient_neg w j p).symm
  time_rule := time_same
  α := α
  cont := cont
  marked := marked
  model := model

#print axioms OriginalSingleCurveHZeroInput.ofNegativeDerivative
end HigherReconstruction.FiniteQuotient.Recognition
end
