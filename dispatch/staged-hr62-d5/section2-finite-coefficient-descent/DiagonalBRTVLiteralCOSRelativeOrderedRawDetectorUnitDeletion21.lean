import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedLocalUnitGeometry21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetectorZeroContexts21

/-! A separate original local unit at a composable cut may be erased
under the fixed (i,j,n) reverse detector if the retained word is
nonempty. The support filter accepts both words in the same degree
or rejects both; in the first case the explicit native relation gives
their common class. This neither identifies a local unit with 1 nor
asserts stability for a mismatched middle vertex. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSOrderedRawDetector_eraseLocalUnit21 {i t j : Slot.{0}} (n : ℤ)
    (pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (hpre : S.matrixIncidence.Path i t ((pre.map (relativeOldBlock21 S)).flatten))
    (hpost : S.matrixIncidence.Path t j ((post.map (relativeOldBlock21 S)).flatten))
    (hne : pre ++ post ≠ []) :
    relativeCOSOrderedRawDetector21 S K i j n
        (rawCobBlockWord21 K (pre ++ (relativeCOSLocalUnitBlock21 S t :: post))) =
      relativeCOSOrderedRawDetector21 S K i j n (rawCobBlockWord21 K (pre ++ post)) := by
  let w := pre ++ (relativeCOSLocalUnitBlock21 S t :: post)
  let v := pre ++ post
  have hw0 : w ≠ [] := fun h => List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp h).2
  have p := relativeCOSLocalUnitContext_paths21 S pre post hpre hpost
  have hw : S.matrixIncidence.Path i j ((w.map (relativeOldBlock21 S)).flatten) := p.1
  have hv : S.matrixIncidence.Path i j ((v.map (relativeOldBlock21 S)).flatten) := p.2
  have e : rawCobBlockWeight21 w = rawCobBlockWeight21 v :=
    relativeCOSLocalUnitContext_weight21 S t pre post
  change relativeCOSOrderedRawDetector21 S K i j n (rawCobBlockWord21 K w) =
    relativeCOSOrderedRawDetector21 S K i j n (rawCobBlockWord21 K v)
  by_cases hd : rawCobBlockWeight21 v = n
  · have dw : rawCobBlockWeight21 w = n := e.trans hd
    rw [relativeCOSOrderedRawDetector_atom21 S K i j n w hw0 hw dw,
      relativeCOSOrderedRawDetector_atom21 S K i j n v hne hv hd]
    let a := relativeOrderedPositiveWordAtom21 S K i j n w hw0 hw dw
    let b := relativeOrderedPositiveWordAtom21 S K i j n v hne hv hd
    let P := relativeCOSOrderedKernelSpan21 S K i j n
    have hk : a - b ∈ P :=
      Submodule.subset_span (show RelativeCOSOrderedKernelWord21 S K i j n (a-b) from
        .insertion t pre post hne hpre hpost hw hv dw hd)
    have hz : P.mkQ (a-b) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hk
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  · have hrw : ¬relativeCOSOrderedDetectorAccepts21 S i j n (FreeMonoid.ofList w) :=
      fun hx => hd (e.symm.trans hx.2.2)
    have hrv : ¬relativeCOSOrderedDetectorAccepts21 S i j n (FreeMonoid.ofList v) :=
      fun hx => hd hx.2.2
    rw [relativeCOSOrderedRawDetector_rejectWord21 S K i j n w hrw,
      relativeCOSOrderedRawDetector_rejectWord21 S K i j n v hrv]

#print axioms relativeCOSOrderedRawDetector_eraseLocalUnit21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
