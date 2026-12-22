import HigherReconstruction.DiagonalSelectedTwRetract
import HigherReconstruction.DiagonalSelectedTwRepresents

/-! Compatibility of the same raw graded coordinates under restriction
of the actual twisting differential. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Suffix
open DiagonalClasses DiagonalTower DiagonalWeights DiagonalEnriched
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {D : Type w} {L : Table.{u,v,w} k D}
  {N : ℕ} {X : Fin N → D} {S : Finset (Fin N)} {W T : D}
  {q r : ∀ i j, (L.hom (X j) (X i)).X 1}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 170000

namespace Frame
/-- Only the active submatrix matters. Inclusions, projections, and
the actual ambient sum are retained definitionally. -/
def adjust (A : Frame L X q S W)
    (h : ∀ i ∈ S, ∀ j ∈ S, q i j = r i j) : Frame L X r S W where
  inc := A.inc
  pr := A.pr
  diag := A.diag
  off := A.off
  total := A.total
  column j hj := by
    rw [A.column j hj]
    apply Finset.sum_congr rfl
    intro i hi
    rw [h i hi j hj]

theorem empty_split (A : Frame L X q ∅ W) (gen : D) : L.GrSplit W gen 0 := by
  have hx : (0 : (L.hom W W).X 0) = L.id W := by simpa only [Finset.sum_empty] using A.total
  let x : L.ZMap W gen 0 := 0
  let y : L.ZMap gen W 0 := 0
  refine ⟨cls (L.hom W gen) 0 x, cls (L.hom gen W) 0 y, ?_⟩
  refine (L.comp_cls (zero_add (0:ℤ)) y x).trans ?_
  apply congrArg (cls (L.hom W W) 0)
  apply Subtype.ext
  change L.m (zero_add 0) (0 : (L.hom gen W).X 0) (0 : (L.hom W gen).X 0) = L.id W
  rw [map_zero,hx]

#print axioms adjust
#print axioms empty_split
end Frame
end HigherReconstruction.PointRecovery.Morita.Table.Suffix
end
