import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedPositiveWordProduct21

/-! Finite linear combinations of the same ordered positive words can be
multiplied without leaving the correct outer ordered slot and total degree.
The pair-index test is read from the original two-atom product in the old
word coordinates. No statement about a categorical or dg quotient is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
open scoped Classical

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

private abbrev relOrderedPosWordPred21 (i j : Slot.{0}) (n : ℤ)
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) : Prop :=
  bs ≠ [] ∧ S.matrixIncidence.Path i j ((bs.map (relativeOldBlock21 S)).flatten) ∧
    rawCobBlockWeight21 bs = n

private theorem relOrderedPosWord_pairPred21 (K : Type) [Field K] (i j r : Slot.{0}) (n m : ℤ)
    (bs cs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (hb : relOrderedPosWordPred21 S i j n bs) (hc : relOrderedPosWordPred21 S j r m cs) :
    relOrderedPosWordPred21 S i r (n+m) (bs ++ cs) := by
  let z := relativeOrderedPositiveWordAppendAtom21 S K i j r n m bs cs hb.1 hb.2.1 hc.2.1 hb.2.2 hc.2.2
  let p := (relativeOrderedPositiveWordAtom21 S K i j n bs hb.1 hb.2.1 hb.2.2).val *
    (relativeOrderedPositiveWordAtom21 S K j r m cs hc.1 hc.2.1 hc.2.2).val
  have hv : z.val = p :=
    relativeOrderedPositiveWordAppendAtom_val21 S K i j r n m bs cs hb.1 hc.1 hb.2.1 hc.2.1 hb.2.2 hc.2.2
  have hp : p ∈ relativeOrderedPositiveWordSupport21 S K i r (n+m) := by
    rw [← hv]
    exact z.property
  have hi : FreeMonoid.ofList (bs ++ cs) ∈ p.support := by
    rw [← hv]
    apply Finsupp.mem_support_iff.mpr
    change (Finsupp.single (FreeMonoid.ofList (bs ++ cs)) (1 : K)) (FreeMonoid.ofList (bs ++ cs)) ≠ 0
    rw [Finsupp.single_eq_same]
    exact one_ne_zero
  exact (Finsupp.mem_supported K p).mp hp hi

theorem relativeOrderedPositiveWord_pairIndex21 (i j r : Slot.{0}) (n m : ℤ)
    (x : relativeOrderedPositiveWordSupport21 S K i j n)
    (y : relativeOrderedPositiveWordSupport21 S K j r m)
    {a b : FreeMonoid (NonemptyBlock21 (relativeRawDegreeIndex21 S))}
    (ha : a ∈ x.val.support) (hb : b ∈ y.val.support) :
    let bs := FreeMonoid.toList (a * b)
    bs ≠ [] ∧ S.matrixIncidence.Path i r ((bs.map (relativeOldBlock21 S)).flatten) ∧
      rawCobBlockWeight21 bs = n+m := by
  change relOrderedPosWordPred21 S i r (n+m) (FreeMonoid.toList (a * b))
  rw [FreeMonoid.toList_mul]
  exact relOrderedPosWord_pairPred21 S K i j r n m _ _
    ((Finsupp.mem_supported K x.val).mp x.property ha)
    ((Finsupp.mem_supported K y.val).mp y.property hb)

def relativeOrderedPositiveWordMul21 (i j r : Slot.{0}) (n m : ℤ)
    (x : relativeOrderedPositiveWordSupport21 S K i j n)
    (y : relativeOrderedPositiveWordSupport21 S K j r m) :
    relativeOrderedPositiveWordSupport21 S K i r (n+m) :=
  ⟨x.val * y.val, by
    have hx : x.val ∈ Supported K (relOrderedPosWordPred21 S i j n) := x.property
    have hy : y.val ∈ Supported K (relOrderedPosWordPred21 S j r m) := y.property
    exact supported_mul (R:=relOrderedPosWordPred21 S i r (n+m)) hx hy
      (relOrderedPosWord_pairPred21 S K i j r n m)⟩

theorem relativeOrderedPositiveWordCoeff_mul21 (i j r : Slot.{0}) (n m : ℤ)
    (x : relativeOrderedPositiveWordSupport21 S K i j n)
    (y : relativeOrderedPositiveWordSupport21 S K j r m) :
    relativeOrderedPositiveWordCoeff21 S K i r (n+m) (relativeOrderedPositiveWordMul21 S K i j r n m x y) =
      relativeOrderedPositiveWordCoeff21 S K i j n x * relativeOrderedPositiveWordCoeff21 S K j r m y := by
  let e := rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)
  rw [relativeOrderedPositiveWordCoeff_raw21 S K i r (n+m), relativeOrderedPositiveWordCoeff_raw21 S K i j n,
    relativeOrderedPositiveWordCoeff_raw21 S K j r m]
  change relativeNormalBlockMk21 S K (e.symm (x.val * y.val)) =
    relativeNormalBlockMk21 S K (e.symm x.val) * relativeNormalBlockMk21 S K (e.symm y.val)
  rw [map_mul, map_mul]

#print axioms relativeOrderedPositiveWord_pairIndex21
#print axioms relativeOrderedPositiveWordMul21
#print axioms relativeOrderedPositiveWordCoeff_mul21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
