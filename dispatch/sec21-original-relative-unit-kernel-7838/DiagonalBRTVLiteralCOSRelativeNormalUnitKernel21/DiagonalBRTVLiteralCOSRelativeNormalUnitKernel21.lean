import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalBlockRing21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawUnitBoundary21

/-! A literal unit-absorption boundary is killed in the ordinary
relative normalization. This is one kernel relation, not the assertion
that the original derivation descends through every relation. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeNormalBlockMk_vertex21 (i : Slot.{0}) :
    let u := bareCobOneBlock21 K [relativeRawUnitLetter21 S i]
    relativeNormalBlockMk21 S K (u*u) = relativeNormalBlockMk21 S K u :=
  relativeNormalBlockMk_rel21 S K (.vertex i)

theorem relativeNormalBlockMk_leftSingleton21 (a : S.labels.Label) :
    let u := relativeRawUnitLetter21 S (S.matrixIncidence.source a)
    let x := relativeRawLabelEquiv21 S a
    relativeNormalBlockMk21 S K (bareCobOneBlock21 K [u] * bareCobOneBlock21 K [x]) =
      relativeNormalBlockMk21 S K (bareCobOneBlock21 K [x]) := by
  dsimp only
  let b : NonemptyBlock21 (relativeRawDegreeIndex21 S) :=
    ⟨[relativeRawLabelEquiv21 S a], List.cons_ne_nil _ _⟩
  have hb : bareCobOneBlock21 K [relativeRawLabelEquiv21 S a] = bareBlock21 K b := by
    rw [bareCobOneBlock21, dif_neg (List.cons_ne_nil _ _)]
  have hp : S.matrixIncidence.Path (S.matrixIncidence.source a) (S.matrixIncidence.target a)
      (relativeOldBlock21 S b) := by
    change S.matrixIncidence.Path (S.matrixIncidence.source a) (S.matrixIncidence.target a)
      ([relativeRawLabelEquiv21 S a].map (relativeRawLabelEquiv21 S).symm)
    simp only [List.map_cons, List.map_nil, Equiv.symm_apply_apply]
    exact .cons rfl rfl (.nil _)
  rw [hb]
  exact relativeNormalBlockMk_rel21 S K (.left _ _ b hp)

theorem relativeNormalBlock_leftBoundary_memKer21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m) (a : S.labels.Label) :
    let u := relativeRawUnitLetter21 S (S.matrixIncidence.source a)
    let x := relativeRawLabelEquiv21 S a
    rawCobDifferential21 (relativeRawOps21 S m) (bareCobOneBlock21 K [u,x]) ∈
      RingHom.ker (relativeNormalBlockMk21 S K).toRingHom := by
  dsimp only
  apply (RingHom.mem_ker _).2
  change relativeNormalBlockMk21 S K
    (rawCobDifferential21 (relativeRawOps21 S m) (bareCobOneBlock21 K
      [relativeRawUnitLetter21 S (S.matrixIncidence.source a), relativeRawLabelEquiv21 S a])) = 0
  rw [relativeRawUnit_leftBoundary21 S st a, map_sub,
    relativeNormalBlockMk_leftSingleton21 S a, sub_self]

#print axioms relativeNormalBlockMk_vertex21
#print axioms relativeNormalBlockMk_leftSingleton21
#print axioms relativeNormalBlock_leftBoundary_memKer21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
