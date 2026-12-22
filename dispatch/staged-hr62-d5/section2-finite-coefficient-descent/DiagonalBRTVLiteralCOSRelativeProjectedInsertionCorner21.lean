import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedCorner21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedSiteSums21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeInsertionPathSupport21

/-! Actual finite-support insertion coefficients stay in the original
endpoint corner after the same relative projection. Each linear defect
is zero on the supported basis before taking the whole original sum. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeProjectedJLinear_corner_ofSupport21 {i j : Slot.{0}}
    {z : Words K (Sigma (relativeRawDegreeIndex21 S))}
    (hz : z ∈ Supported K ((relativeRawIncidence21 S).Path i j)) :
    relativeNormalBlockMk21 S K (bareCobOneBlockLinear21 K z) ∈ relativeProjectedCorner21 S K i j := by
  let Q := RelativeNormalBlockAlgebra21 S K
  let F : Words K (Sigma (relativeRawDegreeIndex21 S)) →ₗ[K] Q :=
    (relativeNormalBlockMk21 S K).toLinearMap.comp (bareCobOneBlockLinear21 K)
  let L : Q →ₗ[K] Q := LinearMap.mul K Q (relativeProjectedVertex21 S K i) - LinearMap.id
  let R : Q →ₗ[K] Q := (LinearMap.mul K Q).flip (relativeProjectedVertex21 S K j) - LinearMap.id
  have hl : (L.comp F) z = 0 := by
    refine linear_kill (L.comp F) ?_ hz
    intro w p
    change relativeProjectedVertex21 S K i *
        relativeNormalBlockMk21 S K (bareCobOneBlockLinear21 K (word w)) -
          relativeNormalBlockMk21 S K (bareCobOneBlockLinear21 K (word w)) = 0
    rw [bareCobOneBlockLinear_word21]
    exact sub_eq_zero.mpr (relativeProjectedJ_left21 S K (relativeRawPath_toOld21 S p))
  have hr : (R.comp F) z = 0 := by
    refine linear_kill (R.comp F) ?_ hz
    intro w p
    change relativeNormalBlockMk21 S K (bareCobOneBlockLinear21 K (word w)) *
        relativeProjectedVertex21 S K j - relativeNormalBlockMk21 S K (bareCobOneBlockLinear21 K (word w)) = 0
    rw [bareCobOneBlockLinear_word21]
    exact sub_eq_zero.mpr (relativeProjectedJ_right21 S K (relativeRawPath_toOld21 S p))
  change relativeProjectedVertex21 S K i * F z - F z = 0 at hl
  change F z * relativeProjectedVertex21 S K j - F z = 0 at hr
  exact (relativeProjectedCorner_mem21 S K i j (F z)).2 ⟨sub_eq_zero.mp hl,sub_eq_zero.mp hr⟩

theorem relativeProjectedInsertionSite_corner21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    {i j : Slot.{0}} {w l u r : List (Sigma (relativeRawDegreeIndex21 S))}
    (p : S.matrixIncidence.Path i j (w.map (relativeRawLabelEquiv21 S).symm))
    (hs : (l,u,r) ∈ insertionSites w) :
    relativeProjectedInsertionAt21 S K m (l,u,r) ∈ relativeProjectedCorner21 S K i j := by
  have q : (relativeRawIncidence21 S).Path i j (l ++ u ++ r) := by
    rw [(mem_insertionSites.mp hs).1]
    exact relativeRawPath_ofOld21 S p
  exact relativeProjectedJLinear_corner_ofSupport21 S K
    (relativeRawInsertionSite_pathSupport21 S st l u r q)

theorem relativeProjectedInsertionSum_corner21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    {i j : Slot.{0}} {w : List (Sigma (relativeRawDegreeIndex21 S))}
    (p : S.matrixIncidence.Path i j (w.map (relativeRawLabelEquiv21 S).symm)) :
    ((insertionSites w).map (relativeProjectedInsertionAt21 S K m)).sum ∈
      relativeProjectedCorner21 S K i j := by
  apply relativeProjectedCorner_listSum21 S K i j
  intro z hz
  rcases List.mem_map.mp hz with ⟨⟨l,u,r⟩,hs,rfl⟩
  exact relativeProjectedInsertionSite_corner21 S K st p hs

#print axioms relativeProjectedJLinear_corner_ofSupport21
#print axioms relativeProjectedInsertionSite_corner21
#print axioms relativeProjectedInsertionSum_corner21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
