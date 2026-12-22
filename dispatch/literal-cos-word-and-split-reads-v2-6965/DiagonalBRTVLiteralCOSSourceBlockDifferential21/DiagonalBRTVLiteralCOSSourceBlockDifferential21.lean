import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedBlockRing21
import HigherReconstruction.DiagonalSelectedTwTransit

/-! The source's own differential formula on a single block, before
proving descent of the signed derivation. We use the actual uncurved
insertionBar and its actual split list, with empty blocks evaluating to
zero, not to the unit of the algebra of block words. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k : Type} [Field k] {J : ℤ → Type}

def bareCobOneBlock21 (k : Type) [Field k] (w : List (Sigma J)) : RawBlockAlgebra21 k J :=
  if h : w = [] then 0 else bareBlock21 k ⟨w,h⟩

def bareCobOneBlockLinear21 (k : Type) [Field k] : Words k (Sigma J) →ₗ[k] RawBlockAlgebra21 k J :=
  Finsupp.linearCombination k fun z => bareCobOneBlock21 k (FreeMonoid.toList z)

theorem bareCobOneBlockLinear_word21 (w : List (Sigma J)) :
    bareCobOneBlockLinear21 k (word w) = bareCobOneBlock21 k w := by
  let b : FreeMonoid (Sigma J) → RawBlockAlgebra21 k J :=
    fun z => bareCobOneBlock21 k (FreeMonoid.toList z)
  change Finsupp.linearCombination k b
    (Finsupp.single (FreeMonoid.ofList w) (1:k)) = b (FreeMonoid.ofList w)
  exact (Finsupp.linearCombination_single (v:=b) k 1 _).trans (one_smul _ _)

def bareCobSplit21 (k : Type) [Field k] (l r : List (Sigma J)) : RawBlockAlgebra21 k J :=
  koszulSign k (degree (susp J) l + 1 - 1) •
    (bareCobOneBlock21 k l * bareCobOneBlock21 k r)

def bareCobBlockDifferential21 (m : Ops k (Sigma J)) (w : List (Sigma J)) :
    RawBlockAlgebra21 k J :=
  bareCobOneBlockLinear21 k (insertionBar (susp J) m (word w)) -
    ((splits w).map fun p => bareCobSplit21 k p.1 p.2).sum

def projectedCobOneBlock21 (u : Sigma J) (w : List (Sigma J)) : NormalizedBlockAlgebra21 k u :=
  normalizedBlockMk21 (k:=k) u (bareCobOneBlock21 k w)

theorem projectedCobOneBlock_nonempty21 (u : Sigma J) (w : List (Sigma J)) (h : w ≠ []) :
    projectedCobOneBlock21 (k:=k) u w = normalizedBlock21 (k:=k) u ⟨w,h⟩ := by
  simp only [projectedCobOneBlock21,bareCobOneBlock21,dif_neg h,normalizedBlock21]

theorem projectedCobOneBlock_unit21 (u : Sigma J) :
    projectedCobOneBlock21 (k:=k) u [u] = 1 :=
  (projectedCobOneBlock_nonempty21 (k:=k) u [u] (by simp)).trans (normalizedBlock_unit21 u)

def projectedCobBlockDifferential21 (u : Sigma J) (m : Ops k (Sigma J)) (w : List (Sigma J)) :
    NormalizedBlockAlgebra21 k u :=
  normalizedBlockMk21 (k:=k) u (bareCobBlockDifferential21 m w)

theorem bareCobBlockDifferential_singleton21 (m : Ops k (Sigma J))
    (hm : ContactDescent.Small.Minimal (susp J) m) (a : Sigma J) :
    bareCobBlockDifferential21 m [a] = 0 := by
  have hsites : insertionSites [a] = [([], [a], [])] := rfl
  have hsplits : splits [a] = [([], [a]), ([a], [])] := rfl
  have hins : insertionBar (susp J) m (word [a]) = 0 := by
    rw [insertionBar_word,hsites]
    simp [insertAt,hm.unary a]
  unfold bareCobBlockDifferential21
  rw [hins,map_zero,hsplits]
  simp [bareCobSplit21,bareCobOneBlock21]

theorem projectedCobBlockDifferential_singleton21 (u : Sigma J) (m : Ops k (Sigma J))
    (hm : ContactDescent.Small.Minimal (susp J) m) (a : Sigma J) :
    projectedCobBlockDifferential21 u m [a] = 0 :=
  (congrArg (fun z => normalizedBlockMk21 (k:=k) u z)
    (bareCobBlockDifferential_singleton21 m hm a)).trans (map_zero _)

#print axioms bareCobBlockDifferential21
#print axioms projectedCobOneBlock_unit21
#print axioms projectedCobBlockDifferential21
#print axioms bareCobBlockDifferential_singleton21
#print axioms projectedCobBlockDifferential_singleton21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
