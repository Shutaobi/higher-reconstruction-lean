import HigherReconstruction.HR67OriginalMarkedListedApplication
import HigherReconstruction.JKCompare
import HigherReconstruction.NBRoot

/-! The original-model field on one actual four-variable side of §7.
It is supplied from the literal marked H⁰ input on the same original
End, using the residue of the very same chart. This does not supply
the geometric evidence, the Booth/folded comparison, or a marked
comparison between the two rings. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedQuotient CompletedGinzburg Moser
open scoped Classical BigOperators

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))

theorem OriginalSingleCurveHZeroInput.hasMarkedModel {D : EndAugmented (k:=k) a}
    (P : OriginalSingleCurveHZeroInput a res D) : HasMarkedModel a res D := by
  letI : Fintype P.J := P.fin
  let d₀ : DecidableEq (Option Unit) := inferInstance
  let d₁ : DecidableEq (Option Unit) :=
    @Option.instDecidableEq Unit (fun i j => Classical.propDecidable (i = j))
  have hd : d₀ = d₁ := by
    funext i j
    exact Subsingleton.elim _ _
  have marked' (i : Option Unit) :
      P.α ((boundariesZero P.E).mkQ (degreeProjection 0 (chart.values (vertex i)))) =
        D.i (@Pi.single (Option Unit) (fun _ => k) _ d₁ i (1 : k)) :=
    (P.marked i).trans (congrArg
      (fun d : DecidableEq (Option Unit) =>
        D.i (@Pi.single (Option Unit) (fun _ => k) _ d i (1 : k))) hd)
  exact HasMarkedModel.ofActualHZero a res D P.q P.W P.E
    P.normal P.reverse_rule P.time_rule P.α P.cont marked' P.model

#print axioms OriginalSingleCurveHZeroInput.hasMarkedModel
end HigherReconstruction.FiniteQuotient.Recognition

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
open FiniteQuotient FiniteQuotient.Recognition FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart
open PCDual.GZ.Jacobi
open Moser.InverseLimit (AffineNullstellensatz)

variable {I k R M : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Fintype I] [IsLocalRing R] [IsDomain R]
    [IsAdicComplete (maximalIdeal R) R] [Module k M] [IsScalarTower k R M]
    {E : Equation k I R} (X : Evidence E M) (t : IW223.{0})

namespace Evidence

/-- Exactly the original-model slot of a marked leg, conditional on
the named literal H⁰ data on this one equation's chosen module. -/
theorem originalMarkedBoundary_fromActualHZero
    (nul : AffineNullstellensatz k)
    (brown : letI := noetherian E; ¬ Isolated R → Single.Listed k (Stable R M))
    (literal :
      letI := noetherian E
      letI := X.input.finite
      ∀ (_ : ¬ Isolated R), ∃ D : EndAugmented (k:=k) (Blocks.oneBlock R M),
        Nonempty (OriginalSingleCurveHZeroInput (Blocks.oneBlock R M) (residue E) D)) :
    letI := noetherian E
    letI := X.input.finite
    ¬ Isolated R → Blocks.Provides M (X.order t).res := by
  letI := noetherian E
  letI := X.input.finite
  have h : ¬ Isolated R → Blocks.Provides M (residue E) := by
    intro hn D
    obtain ⟨D', ⟨P⟩⟩ := literal hn
    obtain ⟨D₀, un, _⟩ := Blocks.prescribed X.input.noFree (residue E) (rootCondition nul) (brown hn)
    have e : D' = D := (un D').trans (un D).symm
    exact (congrArg (fun A : EndAugmented (k:=k) (Blocks.oneBlock R M) =>
      HasMarkedModel (Blocks.oneBlock R M) (residue E) A) e).mp
      (OriginalSingleCurveHZeroInput.hasMarkedModel (Blocks.oneBlock R M) (residue E) P)
  exact (congrArg (fun r : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)) =>
    ¬ Isolated R → Blocks.Provides M r) (X.order_residue t).symm).mp h

#print axioms originalMarkedBoundary_fromActualHZero
end Evidence
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
end
