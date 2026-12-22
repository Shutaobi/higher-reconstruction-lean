import HigherReconstruction.HR67OriginalMarkedNativeDTimeLengthTwo

/-! The two orders of a mixed word in the actual total time differential
of the same marked original P. The positive block has the diagonal
coefficient; the reversed block at the opposite source is its negative.
Even at a loop the two words retain their distinct arrow tags. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg
open scoped Classical BigOperators

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))

namespace OriginalSingleCurveHZeroInput
variable {D : EndAugmented (k:=k) a}
    (P : OriginalSingleCurveHZeroInput a res D)

theorem originalTotalTime_PC_mixedFlip (c d : P.J)
    (hs : P.q.src c = P.q.src d) (ht : P.q.dst c = P.q.dst d) :
    letI := P.fin
    let Q := PCDual.GZ.gamma P.q
    let p : {p : Q.Path // p.arrows.length = 2} :=
      ⟨⟨P.q.src c, [PCDual.GZ.original c, PCDual.GZ.reverse d], ⟨rfl, ht.symm, trivial⟩⟩, rfl⟩
    let u : {p : Q.Path // p.arrows.length = 2} :=
      ⟨⟨P.q.dst d, [PCDual.GZ.reverse d, PCDual.GZ.original c], ⟨rfl, hs, trivial⟩⟩, rfl⟩
    let m := chart.values (((P.E.differential.pc (none : Option Unit)).space.data.pc.d)
      (originalTotalPCTime P.E))
    originalLengthCoordinates Q m 2 p = (if c = d then (1 : k) else 0) ∧
    originalLengthCoordinates Q m 2 u = -originalLengthCoordinates Q m 2 p := by
  letI := P.fin
  let Q := PCDual.GZ.gamma P.q
  let p : {p : Q.Path // p.arrows.length = 2} :=
    ⟨⟨P.q.src c, [PCDual.GZ.original c, PCDual.GZ.reverse d], ⟨rfl, ht.symm, trivial⟩⟩, rfl⟩
  let u : {p : Q.Path // p.arrows.length = 2} :=
    ⟨⟨P.q.dst d, [PCDual.GZ.reverse d, PCDual.GZ.original c], ⟨rfl, hs, trivial⟩⟩, rfl⟩
  let m := chart.values (((P.E.differential.pc (none : Option Unit)).space.data.pc.d)
    (originalTotalPCTime P.E))
  let f : P.J → k := fun b => if c = b ∧ d = b then 1 else 0
  have hpos : originalMomentTwoCoefficients (k:=k) P.q Finset.univ p = ∑ b : P.J, f b := by
    unfold originalMomentTwoCoefficients
    apply Finset.sum_congr rfl
    intro b _
    change ((if P.q.src b = P.q.src c ∧
          [PCDual.GZ.original c, PCDual.GZ.reverse d] = [PCDual.GZ.original b, PCDual.GZ.reverse b]
        then (1 : k) else 0) -
      (if P.q.dst b = P.q.src c ∧
          [PCDual.GZ.original c, PCDual.GZ.reverse d] = [PCDual.GZ.reverse b, PCDual.GZ.original b]
        then 1 else 0)) = f b
    by_cases h : c = b
    · subst b
      simp [f, PCDual.GZ.original, PCDual.GZ.reverse]
    · simp [f, PCDual.GZ.original, PCDual.GZ.reverse, h]
  have hneg : originalMomentTwoCoefficients (k:=k) P.q Finset.univ u = ∑ b : P.J, -f b := by
    unfold originalMomentTwoCoefficients
    apply Finset.sum_congr rfl
    intro b _
    change ((if P.q.src b = P.q.dst d ∧
          [PCDual.GZ.reverse d, PCDual.GZ.original c] = [PCDual.GZ.original b, PCDual.GZ.reverse b]
        then (1 : k) else 0) -
      (if P.q.dst b = P.q.dst d ∧
          [PCDual.GZ.reverse d, PCDual.GZ.original c] = [PCDual.GZ.reverse b, PCDual.GZ.original b]
        then 1 else 0)) = -f b
    by_cases h : d = b
    · subst b
      simp [f, PCDual.GZ.original, PCDual.GZ.reverse]
    · simp [f, PCDual.GZ.original, PCDual.GZ.reverse, h]
  have hdiag : (∑ b : P.J, f b) = (if c = d then (1 : k) else 0) := by
    rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
    · change (if c = c ∧ d = c then (1 : k) else 0) = _
      by_cases h : c = d
      · subst d
        simp
      · rw [if_neg (fun hh : c = c ∧ d = c => h hh.2.symm), if_neg h]
    · intro b _ h
      exact if_neg (fun hh : c = b ∧ d = b => h hh.1.symm)
  change originalLengthCoordinates Q m 2 p = (if c = d then (1 : k) else 0) ∧
    originalLengthCoordinates Q m 2 u = -originalLengthCoordinates Q m 2 p
  have hp : originalLengthCoordinates Q m 2 p = ∑ b : P.J, f b :=
    (originalTotalTime_PC_coeff_lengthTwo_read a res P p).trans hpos
  refine ⟨hp.trans hdiag, ?_⟩
  calc
    _ = ∑ b : P.J, -f b := (originalTotalTime_PC_coeff_lengthTwo_read a res P u).trans hneg
    _ = -(∑ b : P.J, f b) := by rw [Finset.sum_neg_distrib]
    _ = _ := congrArg (fun z : k => -z) hp.symm

#print axioms originalTotalTime_PC_mixedFlip
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
