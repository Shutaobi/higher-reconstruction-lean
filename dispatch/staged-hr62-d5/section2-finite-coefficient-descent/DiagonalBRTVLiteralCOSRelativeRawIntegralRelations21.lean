import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalBlockRing21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarIntegralWordSupport21

/-! Integer homogeneity of exactly the six relations of the mixed relative
ordinary quotient. Each side is in the same actual raw homogeneous subspace;
parity alone is not used to infer integer degree and no direct-sum quotient
criterion is assumed here. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeRawUnitWeight21 (i : Slot.{0}) :
    degree (susp (relativeRawDegreeIndex21 S)) [relativeRawUnitLetter21 S i] + 1 = 0 := by
  have h : susp (relativeRawDegreeIndex21 S) (relativeRawUnitLetter21 S i) = -1 :=
    (relativeRawLabelEquiv_degree21 S (S.unitLabel i)).trans rfl
  simp [degree,h]

theorem relativeRawPlacedWeight21 (i j : Slot.{0}) (n : ℤ) (a : S.rankIdx i j n) :
    degree (susp (relativeRawDegreeIndex21 S)) [relativeRawLetter21 S i j n a] + 1 = n := by
  have h : susp (relativeRawDegreeIndex21 S) (relativeRawLetter21 S i j n a) = n - 1 :=
    (relativeRawLabelEquiv_degree21 S (S.place i j n a)).trans rfl
  simp [degree,h]

variable (K : Type) [Field K]

theorem relativeRawIntegralPiece_block21 (b : NonemptyBlock21 (relativeRawDegreeIndex21 S)) :
    bareBlock21 K b ∈ rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) (rawCobGeneratorWeight21 b) := by
  have h := rawCobIntegralPiece_word21 (k:=K) [b]
  simpa only [rawCobBlockWord21,rawCobBlockWeight21,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,List.sum_cons,List.sum_nil,mul_one,add_zero,rawCobGeneratorWeight21] using h

theorem relativeRawIntegralPiece_nonempty21
    (w : List (Sigma (relativeRawDegreeIndex21 S))) (hw : w ≠ []) :
    bareCobOneBlock21 K w ∈ rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S)
      (degree (susp (relativeRawDegreeIndex21 S)) w + 1) := by
  rw [bareCobOneBlock21,dif_neg hw]
  exact relativeRawIntegralPiece_block21 S K ⟨w,hw⟩

theorem relativeRawIntegralPiece_vertex21 (i : Slot.{0}) :
    bareCobOneBlock21 K [relativeRawUnitLetter21 S i] ∈
      rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) 0 := by
  rw [← relativeRawUnitWeight21 S i]
  exact relativeRawIntegralPiece_nonempty21 S K _ (List.cons_ne_nil _ _)

theorem relativeRawIntegralPiece_arrow21 (i j : Slot.{0}) (n : ℤ) (a : S.rankIdx i j n) :
    bareCobOneBlock21 K [relativeRawLetter21 S i j n a] ∈
      rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) n := by
  have h := relativeRawIntegralPiece_nonempty21 S K [relativeRawLetter21 S i j n a]
    (List.cons_ne_nil _ _)
  rwa [relativeRawPlacedWeight21 S i j n a] at h

theorem relativeNormalBlockRel_integral21 {x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (h : RelativeNormalBlockRel21 S K x y) :
    ∃ n : ℤ, x ∈ rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) n ∧
      y ∈ rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) n := by
  cases h with
  | vertex i =>
    have hi := relativeRawIntegralPiece_vertex21 S K i
    exact ⟨0,by simpa only [zero_add] using rawCobIntegralPiece_mul21 hi hi,hi⟩
  | orthogonal i j hne =>
    have hi := relativeRawIntegralPiece_vertex21 S K i
    have hj := relativeRawIntegralPiece_vertex21 S K j
    exact ⟨0,by simpa only [zero_add] using rawCobIntegralPiece_mul21 hi hj,Submodule.zero_mem _⟩
  | left i j b hp =>
    have hi := relativeRawIntegralPiece_vertex21 S K i
    have hb := relativeRawIntegralPiece_block21 S K b
    exact ⟨_,by simpa only [zero_add] using rawCobIntegralPiece_mul21 hi hb,hb⟩
  | right i j b hp =>
    have hj := relativeRawIntegralPiece_vertex21 S K j
    have hb := relativeRawIntegralPiece_block21 S K b
    exact ⟨_,by simpa only [add_zero] using rawCobIntegralPiece_mul21 hb hj,hb⟩
  | off b hp =>
    exact ⟨_,relativeRawIntegralPiece_block21 S K b,Submodule.zero_mem _⟩
  | high i b hu hn =>
    exact ⟨_,relativeRawIntegralPiece_block21 S K b,Submodule.zero_mem _⟩

#print axioms relativeRawUnitWeight21
#print axioms relativeRawPlacedWeight21
#print axioms relativeRawIntegralPiece_block21
#print axioms relativeRawIntegralPiece_nonempty21
#print axioms relativeRawIntegralPiece_vertex21
#print axioms relativeRawIntegralPiece_arrow21
#print axioms relativeNormalBlockRel_integral21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
