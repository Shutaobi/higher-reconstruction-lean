import HigherReconstruction.HR67OriginalMarkedOrdinaryCutPath
import HigherReconstruction.GKModel

/-! On the actual two-block marking, the surviving vertex of the
already constructed chosen cut path is literally some (). This
appends only the existing Ginzburg relabeling to that ordinary path.
It requires neither an isomorphism of the two stable algebras nor
transport of a Postnikov class along a prescribed isomorphism. -/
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

local notation "Λ" => Module.End R (R × M)
local notation "𝓂" => maximalIdeal R

theorem originalMarkedSingleCurveModelFromHZero
    (D : EndAugmented (k:=k) a) {J : Type} [Fintype J]
    (q : GradedQuiver (Option Unit) J) (W : Moser.Series k J)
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
    Jacobi.Extension.Model (Source.dg ((C R M).data k)) := by
  let P := PCDual.GZ.Literal.presentation none E W normal hrev htime
  let d₀ : DecidableEq (Option Unit) := inferInstance
  let d₁ : DecidableEq (Option Unit) :=
    @Option.instDecidableEq Unit (fun i j => Classical.propDecidable (i = j))
  have hd : d₀ = d₁ := by
    funext i j
    exact Subsingleton.elim _ _
  have marked' (i : Option Unit) :
      α ((boundariesZero E).mkQ (degreeProjection 0 (chart.values (vertex i)))) =
        D.i (@Pi.single (Option Unit) (fun _ => k) _ d₁ i (1 : k)) :=
    (marked i).trans (congrArg
      (fun d : DecidableEq (Option Unit) =>
        D.i (@Pi.single (Option Unit) (fun _ => k) _ d i (1 : k))) hd)
  have cutPath : DG.Zigzag (Source.dg ((C R M).data k)) P.target.dg :=
    originalMarkedOrdinaryCutPath a res D q W E normal hrev htime α cont marked' model
  have h : (some () : Option Unit) ≠ none := by decide
  have hs : ∀ j : Option Unit, j ≠ none → j = some () := by
    intro j hj
    cases j with
    | none => exact (hj rfl).elim
    | some j => cases j; rfl
  let L := single_vertex q none (some ()) h hs (Equiv.refl {j : J // survives q none j})
  exact ⟨{j : J // survives q none j}, inferInstance, L.potential P.normal, L.image P.normal P.target,
    ⟨DG.Zigzag.fwd cutPath (L.reindex P.normal P.target)⟩⟩

#print axioms originalMarkedSingleCurveModelFromHZero
end HigherReconstruction.FiniteQuotient.Recognition
end
