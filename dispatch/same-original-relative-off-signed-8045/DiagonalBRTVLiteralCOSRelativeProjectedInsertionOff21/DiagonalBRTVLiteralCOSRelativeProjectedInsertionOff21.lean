import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedBlock21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawPathRead21

/-! The insertion part of the original raw differential is killed on
an off-block. Reflects is used on the actual supported basis words and
does not replace the original finite insertion sum. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeProjectedJLinear21 :
    Words K (Sigma (relativeRawDegreeIndex21 S)) →ₗ[K] RelativeNormalBlockAlgebra21 S K :=
  (relativeNormalBlockMk21 S K).toLinearMap.comp (bareCobOneBlockLinear21 K)

theorem relativeProjectedJLinear_word21 (w : List (Sigma (relativeRawDegreeIndex21 S))) :
    relativeProjectedJLinear21 S K (word w) = relativeProjectedJ21 S K w := by
  change relativeNormalBlockMk21 S K (bareCobOneBlockLinear21 K (word w)) = _
  rw [bareCobOneBlockLinear_word21]
  rfl

theorem relativeProjected_insertionSite_off21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (l u r : List (Sigma (relativeRawDegreeIndex21 S)))
    (h : ¬ ∃ i j, S.matrixIncidence.Path i j
      ((l ++ u ++ r).map (relativeRawLabelEquiv21 S).symm)) :
    relativeProjectedJLinear21 S K
      (insertAt (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m) (l,u,r)) = 0 := by
  have hx := FiniteTw.Composable.inserted (relativeRawOps_typed21 S st)
    (relativeRawOps_off21 S st) (susp (relativeRawDegreeIndex21 S)) l u r
  refine linear_kill (relativeProjectedJLinear21 S K) ?_ hx
  intro w hw
  rw [relativeProjectedJLinear_word21]
  apply relativeProjectedJ_off21 S K
  rintro ⟨i,j,p⟩
  exact h ⟨i,j,relativeRawPath_toOld21 S (hw i j (relativeRawPath_ofOld21 S p))⟩

theorem relativeProjected_rawInsertion_off21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (w : List (Sigma (relativeRawDegreeIndex21 S)))
    (h : ¬ ∃ i j, S.matrixIncidence.Path i j (w.map (relativeRawLabelEquiv21 S).symm)) :
    relativeNormalBlockMk21 S K (bareCobOneBlockLinear21 K
      (insertionBar (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m) (word w))) = 0 := by
  change relativeProjectedJLinear21 S K
    (insertionBar (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m) (word w)) = 0
  rw [insertionBar_word, map_list_sum, List.map_map]
  apply List.sum_eq_zero
  intro x hx
  rcases List.mem_map.mp hx with ⟨⟨l,u,r⟩,hp,rfl⟩
  have h' : ¬ ∃ i j, S.matrixIncidence.Path i j
      ((l ++ u ++ r).map (relativeRawLabelEquiv21 S).symm) := by
    rw [(mem_insertionSites.mp hp).1]
    exact h
  exact relativeProjected_insertionSite_off21 S K st l u r h'

#print axioms relativeProjectedJLinear_word21
#print axioms relativeProjected_insertionSite_off21
#print axioms relativeProjected_rawInsertion_off21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
