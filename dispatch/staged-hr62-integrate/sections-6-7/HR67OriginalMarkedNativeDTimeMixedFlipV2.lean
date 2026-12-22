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
    have hpYes : (P.q.src b = p.val.start ∧
        p.val.arrows = [PCDual.GZ.original b, PCDual.GZ.reverse b]) ↔ c = b ∧ d = b := by
      change (P.q.src b = P.q.src c ∧
        [PCDual.GZ.original (I:=Option Unit) c, PCDual.GZ.reverse d] =
          [PCDual.GZ.original b, PCDual.GZ.reverse b]) ↔ _
      by_cases h : c = b
      · subst b
        simp [PCDual.GZ.original, PCDual.GZ.reverse]
      · simp [PCDual.GZ.original, PCDual.GZ.reverse, h]
    have hpNo : ¬(P.q.dst b = p.val.start ∧
        p.val.arrows = [PCDual.GZ.reverse b, PCDual.GZ.original b]) := by
      rintro ⟨_, he⟩
      change [PCDual.GZ.original (I:=Option Unit) c, PCDual.GZ.reverse d] =
        [PCDual.GZ.reverse b, PCDual.GZ.original b] at he
      have h := (List.cons.inj he).1
      simp [PCDual.GZ.original, PCDual.GZ.reverse] at h
    by_cases h : c = b ∧ d = b
    · have hf : f b = 1 := if_pos h
      rw [if_pos (hpYes.mpr h), if_neg hpNo, sub_zero, hf]
    · have hf : f b = 0 := if_neg h
      rw [if_neg (fun hp => h (hpYes.mp hp)), if_neg hpNo, sub_zero, hf]
  have hneg : originalMomentTwoCoefficients (k:=k) P.q Finset.univ u = ∑ b : P.J, -f b := by
    unfold originalMomentTwoCoefficients
    apply Finset.sum_congr rfl
    intro b _
    have huNo : ¬(P.q.src b = u.val.start ∧
        u.val.arrows = [PCDual.GZ.original b, PCDual.GZ.reverse b]) := by
      rintro ⟨_, he⟩
      change [PCDual.GZ.reverse (I:=Option Unit) d, PCDual.GZ.original c] =
        [PCDual.GZ.original b, PCDual.GZ.reverse b] at he
      have h := (List.cons.inj he).1
      simp [PCDual.GZ.original, PCDual.GZ.reverse] at h
    have huYes : (P.q.dst b = u.val.start ∧
        u.val.arrows = [PCDual.GZ.reverse b, PCDual.GZ.original b]) ↔ c = b ∧ d = b := by
      change (P.q.dst b = P.q.dst d ∧
        [PCDual.GZ.reverse (I:=Option Unit) d, PCDual.GZ.original c] =
          [PCDual.GZ.reverse b, PCDual.GZ.original b]) ↔ _
      by_cases h : d = b
      · subst b
        simp [PCDual.GZ.original, PCDual.GZ.reverse]
      · simp [PCDual.GZ.original, PCDual.GZ.reverse, h]
    by_cases h : c = b ∧ d = b
    · have hf : f b = 1 := if_pos h
      rw [if_neg huNo, if_pos (huYes.mpr h), zero_sub, hf]
    · have hf : f b = 0 := if_neg h
      rw [if_neg huNo, if_neg (fun hu => h (huYes.mp hu)), zero_sub, hf]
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
