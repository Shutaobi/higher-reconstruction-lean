import HigherReconstruction.HR67OriginalDeletedMoserFiniteCut
import HigherReconstruction.HR67OriginalMarkedListedApplication
import HigherReconstruction.GJTimes

/-! The genuine unit of the literal deleted target for this original
marked model is sent to the Moser word unit on the same relabeling, and
hence to the unit in every actual finite word cutoff. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedQuotient CompletedGinzburg Moser Moser.InverseLimit
open scoped Classical

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
namespace OriginalSingleCurveHZeroInput
variable {D : EndAugmented (k:=k) a}
    (P : OriginalSingleCurveHZeroInput a res D)
    {K : Type} [Fintype K] (L : PCDual.GZ.Relabel P.q none (PCDual.GZ.bouquet K))

theorem originalDeletedMoserTargetUnit :
    letI := P.fin
    let T := (Literal.presentation (none : Option Unit) P.E P.W P.normal P.reverse_rule P.time_rule).target
    Relabel.originalDeletedMoserWordSeries L T.ambient.unit = (fUnit : WordSeries k K) := by
  letI := P.fin
  let T := (Literal.presentation (none : Option Unit) P.E P.W P.normal P.reverse_rule P.time_rule).target
  change Relabel.originalDeletedMoserWordSeries L T.ambient.unit = (fUnit : WordSeries k K)
  apply Subtype.ext
  apply Jacobi.eq_of_read (Relabel.originalDeletedMoserWordSeries L T.ambient.unit).property
    (show WordSeries k K from fUnit).property
  funext w
  change (Relabel.originalDeletedMoserWordSeries L T.ambient.unit).val w.length w =
    Jacobi.readList k K (put 0 (word k ([] : List K))) w
  calc
    _ = T.ambient.unit (L.graded.forward (wordPoint w).val) :=
      Relabel.originalDeletedMoserWordCoeff L T.ambient.unit w
    _ = if w = [] then (1:k) else 0 := by
      rw [T.one, Relabel.originalDeletedZeroWord_arrows L w]
      by_cases h : w = []
      · rw [if_pos (List.map_eq_nil_iff.mpr h), if_pos h]
      · rw [if_neg (fun he => h (List.map_eq_nil_iff.mp he)), if_neg h]
    _ = _ := (Jacobi.unit_read (k:=k) w).symm

theorem originalDeletedMoserTargetFiniteUnit (N : ℕ) :
    letI := P.fin
    let T := (Literal.presentation (none : Option Unit) P.E P.W P.normal P.reverse_rule P.time_rule).target
    trunc (N+1) (Relabel.originalDeletedMoserWordSeries L T.ambient.unit) =
      trunc (N+1) (fUnit : WordSeries k K) := by
  letI := P.fin
  exact congrArg (trunc (N+1)) (originalDeletedMoserTargetUnit a res P L)

#print axioms originalDeletedMoserTargetUnit
#print axioms originalDeletedMoserTargetFiniteUnit
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
