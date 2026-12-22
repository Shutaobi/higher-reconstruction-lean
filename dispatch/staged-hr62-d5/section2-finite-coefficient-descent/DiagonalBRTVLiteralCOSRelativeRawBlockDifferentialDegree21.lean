import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawIntegralRelations21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceInsertionWeight21
import HigherReconstruction.DiagonalBRTVLiteralCOSDecodedSplitAt21

/-! The literal raw B−S differential of a block raises integral degree by one
on the same mixed alphabet. This concerns the original raw free algebra,
not tag descent, relative quotient stability, or a claim about square zero. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeRawIntegralPiece_oneBlockAll21 (w : List (Sigma (relativeRawDegreeIndex21 S))) :
    bareCobOneBlock21 K w ∈ rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S)
      (degree (susp (relativeRawDegreeIndex21 S)) w + 1) := by
  by_cases hw : w = []
  · rw [bareCobOneBlock21,dif_pos hw]
    exact Submodule.zero_mem _
  · exact relativeRawIntegralPiece_nonempty21 S K w hw

theorem relativeRawIntegralPiece_oneBlockLinear21 {n : ℤ} {z : Words K (Sigma (relativeRawDegreeIndex21 S))}
    (hz : z ∈ BarTriangular.Homogeneous K (susp (relativeRawDegreeIndex21 S)) n) :
    bareCobOneBlockLinear21 K z ∈ rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) (n+1) := by
  unfold bareCobOneBlockLinear21
  apply BarTriangular.combination_mem
  intro p hp
  have hn : degree (susp (relativeRawDegreeIndex21 S)) (FreeMonoid.toList p) = n :=
    (Finsupp.mem_supported K _).mp hz hp
  rw [← hn]
  exact relativeRawIntegralPiece_oneBlockAll21 S K (FreeMonoid.toList p)

theorem relativeRawIntegralPiece_bareSplit21 (w l r : List (Sigma (relativeRawDegreeIndex21 S)))
    (h : (l,r) ∈ splits w) :
    bareCobSplit21 K l r ∈ rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S)
      (degree (susp (relativeRawDegreeIndex21 S)) w + 1 + 1) := by
  have hm := rawCobIntegralPiece_mul21
    (relativeRawIntegralPiece_oneBlockAll21 S K l) (relativeRawIntegralPiece_oneBlockAll21 S K r)
  rw [blockSplitDegree21 w l r (mem_splits.mp h)] at hm
  change koszulSign K (degree (susp (relativeRawDegreeIndex21 S)) l + 1 - 1) •
    (bareCobOneBlock21 K l * bareCobOneBlock21 K r) ∈ _
  exact Submodule.smul_mem _ _ hm

theorem relativeRawIntegralPiece_bareSplitSum21 (w : List (Sigma (relativeRawDegreeIndex21 S))) :
    ((splits w).map fun p => bareCobSplit21 K p.1 p.2).sum ∈
      rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S)
        (degree (susp (relativeRawDegreeIndex21 S)) w + 1 + 1) := by
  have he : ∀ p ∈ splits w, bareCobSplit21 K p.1 p.2 ∈
      rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S)
        (degree (susp (relativeRawDegreeIndex21 S)) w + 1 + 1) := by
    rintro ⟨l,r⟩ hp
    exact relativeRawIntegralPiece_bareSplit21 S K w l r hp
  generalize splits w = ps at he ⊢
  induction ps with
  | nil => exact Submodule.zero_mem _
  | cons p ps ih =>
    exact Submodule.add_mem _ (he p List.mem_cons_self)
      (ih (fun t ht => he t (List.mem_cons_of_mem _ ht)))

theorem relativeRawIntegralPiece_dBlock21 {m : Ops K S.labels.Label}
    (hm : ContactDescent.Small.Minimal (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m))
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S)) :
    rawCobDifferential21 (relativeRawOps21 S m) (bareBlock21 K b) ∈
      rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) (rawCobGeneratorWeight21 b + 1) := by
  rw [rawCobDifferential_block21]
  exact Submodule.sub_mem _
    (relativeRawIntegralPiece_oneBlockLinear21 S K (cosOriginalInsertion_grade21 hm b.val))
    (relativeRawIntegralPiece_bareSplitSum21 S K b.val)

#print axioms relativeRawIntegralPiece_oneBlockAll21
#print axioms relativeRawIntegralPiece_oneBlockLinear21
#print axioms relativeRawIntegralPiece_bareSplit21
#print axioms relativeRawIntegralPiece_bareSplitSum21
#print axioms relativeRawIntegralPiece_dBlock21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
