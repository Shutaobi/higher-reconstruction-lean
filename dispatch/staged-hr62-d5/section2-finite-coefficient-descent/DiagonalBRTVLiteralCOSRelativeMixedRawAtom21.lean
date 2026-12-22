import HigherReconstruction.DiagonalBRTVLiteralCOSRawSingletonCycle21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawShiftLabels21

/-! Both original ordered mixed singleton blocks, before relative
normalization. The inputs are the actual shifted basis and the already
existing objectwise table (in the application, q.p.all_rows). -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeMixedRawAtom21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (i j : Slot.{0}) (n : ℤ) (b : S.rankIdx i j n) :
    let a := relativeRawLetter21 S i j n b
    S.matrixIncidence.Path i j [S.place i j n b] ∧
      rawCobDifferential21 (relativeRawOps21 S m) (bareCobOneBlock21 K [a]) = 0 ∧
      rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)
        (bareCobOneBlock21 K [a]) = word [⟨[a], List.cons_ne_nil _ _⟩] := by
  exact ⟨.cons rfl rfl (.nil j),
    rawCobDifferential_singleton_ofUnary21 (relativeRawOps21 S m) _
      (relativeRawOps_unary21 S st _),
    rawCobWordCoordinates_singleton21 (k:=K) _⟩

/-- In the actual two marked blocks, reversing the ordered pair changes
the basis address. This is not a statement about distinct underlying
objects after confinement, only about the original ordered labels. -/
theorem relativeMixedRawOppositeLetters_ne21 (p q : ℤ)
    (a : S.rankIdx S.labels.originE S.labels.originT p)
    (b : S.rankIdx S.labels.originT S.labels.originE q) :
    relativeRawLetter21 S S.labels.originE S.labels.originT p a ≠
      relativeRawLetter21 S S.labels.originT S.labels.originE q b := by
  intro e
  have he : S.place S.labels.originE S.labels.originT p a =
      S.place S.labels.originT S.labels.originE q b := (relativeRawLabelEquiv21 S).injective e
  have h : S.labels.originE = S.labels.originT := congrArg S.matrixIncidence.source he
  have hbit : false = true := congrArg Prod.fst h
  cases hbit

#print axioms relativeMixedRawAtom21
#print axioms relativeMixedRawOppositeLetters_ne21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
