import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarCleanWordGrade21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceBlockDifferential21

/-! Literal clean-coordinate reads of the two cells of the fixed
ordered two-letter slice. Neither uses a quasi-isomorphism. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

def normalizedCobCleanSingleton21 (a : Sigma J) (ha : a ≠ u) : CleanBlock21 u :=
  ⟨⟨[a],by simp⟩, by simpa only [List.mem_singleton] using Ne.symm ha⟩

def normalizedCobCleanPair21 (a b : Sigma J) (ha : a ≠ u) (hb : b ≠ u) : CleanBlock21 u :=
  ⟨⟨[a,b],by simp⟩, by simp [Ne.symm ha,Ne.symm hb]⟩

theorem normalizedCobPairUncut_coordinates21 (a b : Sigma J) (ha : a ≠ u) (hb : b ≠ u) :
    normalizedCobCleanWordCoordinates21 k u (projectedCobOneBlock21 (k:=k) u [a,b]) =
      word [normalizedCobCleanPair21 u a b ha hb] := by
  rw [projectedCobOneBlock_nonempty21 u [a,b] (by simp)]
  exact normalizedCobCleanWordCoordinates_block21 u (normalizedCobCleanPair21 u a b ha hb)

theorem normalizedCobPairCut_coordinates21 (a b : Sigma J) (ha : a ≠ u) (hb : b ≠ u) :
    normalizedCobCleanWordCoordinates21 k u
      (projectedCobOneBlock21 (k:=k) u [a] * projectedCobOneBlock21 (k:=k) u [b]) =
      word [normalizedCobCleanSingleton21 u a ha, normalizedCobCleanSingleton21 u b hb] := by
  have h (v : Sigma J) (hv : v ≠ u) :
      normalizedCobCleanWordCoordinates21 k u (projectedCobOneBlock21 (k:=k) u [v]) =
        word [normalizedCobCleanSingleton21 u v hv] := by
    rw [projectedCobOneBlock_nonempty21 u [v] (by simp)]
    exact normalizedCobCleanWordCoordinates_block21 u (normalizedCobCleanSingleton21 u v hv)
  rw [map_mul,h a ha,h b hb]
  exact (word_append [normalizedCobCleanSingleton21 u a ha] [normalizedCobCleanSingleton21 u b hb]).symm

#print axioms normalizedCobPairUncut_coordinates21
#print axioms normalizedCobPairCut_coordinates21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
