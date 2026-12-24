import HigherReconstruction.PaperJoins.Sec033ActualRelativeFoldPreservesStrictUnits
import HigherReconstruction.PaperJoins.Sec033ActualRelativeFoldedBarSquareAndChain
import HigherReconstruction.PaperJoins.Sec033ActualRelativeFoldLeftQuasiFromAllIntegerLevels
import HigherReconstruction.PaperJoins.Sec033ActualNativeFoldedKoszulDiffMulSameRawArrays
import HigherReconstruction.PaperJoins.Sec033ActualStrictRelativeLocalSmithModel

/-! The actual fixed-period local Smith model folds to a strictly unital
minimal parity model of the same literal folded Koszul DG algebra.
All source/target operations and the actual quasi-isomorphism are
specified. The only subsequent input is ordinary parity-graded strictly
unital minimal model uniqueness over a field, applied to these data. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
open HigherReconstruction.Characteristic.K
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.DiagonalDGA
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open KoszulModel
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {A : Type (max u v)}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

/-- Actual target operation presentation and exact folded minimal
comparison. The parity morphism is the residue-fold of M.arrow,
not an arbitrary map to another dg algebra. -/
structure ActualRelativeFoldedLocalData33 (b : I→MvPowerSeries I k) (d : Bool)
    (P : ActualPeriodicDG33 (model b d)) (g : A→ℤ) (u : A)
    (m : List (A×ℤ)→Letters k (A×ℤ))
    (M : Minimal b d (wt d g) m) : Prop where
  targetParity : Parity (relativeBaseGrade33 d KoszulModel.g) (relativeBaseGrade33 d KoszulModel.g) 1
    (relativeFoldArray33 d (operations b d))
  targetSquare : (insertionBar (relativeBaseGrade33 d KoszulModel.g)
    (relativeFoldArray33 d (operations b d))).comp
      (insertionBar (relativeBaseGrade33 d KoszulModel.g) (relativeFoldArray33 d (operations b d)))=0
  targetHigher : ∀ w,2<w.length → relativeFoldArray33 d (operations b d) w=0
  targetDiff : ∀ a (x : (model b d).c.X (foldDegree33 a)),
    (nativeFoldedCoordinates33 b d (foldDegree33 (!a)) (actualFoldDiff33 P a x)).val =
      unary (relativeFoldArray33 d (operations b d))
        (nativeFoldedCoordinates33 b d (foldDegree33 a) x).val
  targetMul : ∀ a c (x : (model b d).c.X (foldDegree33 a)) (y : (model b d).c.X (foldDegree33 c)),
    (nativeFoldedCoordinates33 b d (foldDegree33 (foldParitySum33 a c))
      (koszulSign k (foldDegree33 a-1) • actualFoldMul33 P a c x y)).val =
      HigherReconstruction.BarVariation.taylor (relativeFoldArray33 d (operations b d))
        (HigherReconstruction.BarTriangular.letter (nativeFoldedCoordinates33 b d (foldDegree33 a) x).val *
          HigherReconstruction.BarTriangular.letter (nativeFoldedCoordinates33 b d (foldDegree33 c) y).val)
  sourceParity : Parity (relativeBaseGrade33 d g) (relativeBaseGrade33 d g) 1 (relativeFoldArray33 d m)
  sourceSquare : (insertionBar (relativeBaseGrade33 d g) (relativeFoldArray33 d m)).comp
    (insertionBar (relativeBaseGrade33 d g) (relativeFoldArray33 d m))=0
  sourceMinimal : ∀ a,relativeFoldArray33 d m [a]=0
  sourceUnit : Unital (relativeBaseGrade33 d g) (relativeCollapseLabel33 d (u,0)) (relativeFoldArray33 d m)
  arrowParity : Parity (relativeBaseGrade33 d g) (relativeBaseGrade33 d KoszulModel.g) 0
    (relativeFoldArray33 d M.arrow.f)
  arrowChain : (expand (relativeFoldArray33 d M.arrow.f)).comp
    (insertionBar (relativeBaseGrade33 d g) (relativeFoldArray33 d m)) =
      (insertionBar (relativeBaseGrade33 d KoszulModel.g) (relativeFoldArray33 d (operations b d))).comp
        (expand (relativeFoldArray33 d M.arrow.f))
  arrowQuasi : LeftQuasi (relativeFoldArray33 d M.arrow.f) (relativeFoldArray33 d (operations b d))
  arrowUnit : relativeFoldArray33 d M.arrow.f [relativeCollapseLabel33 d (u,0)] =
    (nativeFoldedCoordinates33 b d 0 (model b d).u).val
  arrowHigher : ∀ w,relativeCollapseLabel33 d (u,0)∈w → 2≤w.length →
    relativeFoldArray33 d M.arrow.f w=0

omit [CharZero k] in
theorem actualRelativeFoldedLocalDataOfOriginal33
    {b : I→MvPowerSeries I k} {d : Bool} (P : ActualPeriodicDG33 (model b d))
    (hp : NativeActualPeriodCompatible33 b d P) {g : A→ℤ} {u : A}
    {m : List (A×ℤ)→Letters k (A×ℤ)}
    (M : Minimal b d (wt d g) m) (hu : WithUnit (u,0) M)
    (mb : RelativePeriodArray33 (factor d) m)
    (mg : ∀ w a,a∈(m w).support → wt d g a=degree (wt d g) w+1)
    (fb : RelativePeriodArray33 (factor d) M.arrow.f) :
    ActualRelativeFoldedLocalData33 b d P g u m M := by
  let r := operations b d
  have rb : RelativePeriodArray33 (factor d) r :=
    originalUnfolded_is_relative33 d KoszulModel.g KoszulModel.g 1 _ (raw_grade b)
  have rg (w : List (Label k I×ℤ)) (a : Label k I×ℤ)
      (ha : a∈(r w).support) : wt d KoszulModel.g a=degree (wt d KoszulModel.g) w+1 :=
    ((raw_grade b).support d w a ha).1
  have fg (w : List (A×ℤ)) (a : Label k I×ℤ)
      (ha : a∈(M.arrow.f w).support) : wt d KoszulModel.g a=degree (wt d g) w+0 := by
    rw [add_zero]
    by_cases e : w=[]
    · rw [e,M.arrow.empty] at ha; simp at ha
    · exact M.arrow.grade w e a ha
  have fg' (w : List (A×ℤ)) (a : Label k I×ℤ)
      (ha : a∈(M.arrow.f w).support) : wt d KoszulModel.g a=degree (wt d g) w := by
    simpa only [add_zero] using fg w a ha
  have rgrade (n : ℤ) (x : Letters k (Label k I×ℤ)) (hx : x∈Fiber k (wt d KoszulModel.g) n) :
      unary r x∈Fiber k (wt d KoszulModel.g) (n+1) :=
    (raw_grade b).unary_fiber hx
  refine ⟨relativeFoldArray_parity33 d _ _ 1 r rg,
    relativeFold_square33 d _ r rb rg (target_square b d),?_,
    nativeFoldedDiff_sameRaw33 b d P hp,nativeFoldedMul_sameRaw33 b d P hp,
    relativeFoldArray_parity33 d g g 1 m mg,relativeFold_square33 d g m mb mg M.squares,
    relativeFold_minimal33 d g m mb mg M.vanishes,relativeFold_unital33 d g u m mb mg hu.source,
    relativeFoldArray_parity33 d g _ 0 M.arrow.f fg,
    relativeFold_chain33 d g _ m r M.arrow.f mb rb fb mg rg fg' M.arrow.chain,
    relativeFold_leftQuasi33 d g _ M.arrow.f r fb rb fg rg rgrade M.arrow.qi,?_,?_⟩
  · intro w hw
    rw [relativeFold_on_representatives33 d _ _ 1 r rb rg]
    change relativeUnaryProjection33 d (operations b d (w.map (relativeBaseRepresentative33 d)))=0
    rw [no_higher b d (w.map (relativeBaseRepresentative33 d)) (by simpa only [List.length_map] using hw),map_zero]
  · rw [relativeFold_on_representatives33 d g _ 0 M.arrow.f fb fg,
      List.map_cons,List.map_nil,relativeRepresentative_unit33]
    have hg : M.arrow.f [(u,0)]∈Fiber k (wt d KoszulModel.g) (-1) := by
      apply fiber_iff.mpr
      intro a ha
      rw [fg' _ _ ha]
      simpa only [degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using hu.source.degree
    let z : KoszulModel.target k I d 0 := ⟨_,hg⟩
    have e : dg b d 0 z=(model b d).u := hu.sends
    rw [nativeFoldedCoordinates_value33,←e,LinearEquiv.symm_apply_apply]
  · exact relativeFold_normalized33 d g _ u M.arrow.f fb fg hu.normalized

#print axioms actualRelativeFoldedLocalDataOfOriginal33
end HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
