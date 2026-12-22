import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedKernelWords21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedPositiveWordBilinear21

/-! Right and left multiplication by a single actual ordered word atom
transport the displayed COS kernel-word generators. The product is the
existing native finite-word multiplication and the target degree is n+m.
No assertion about the whole kernel of the original quotient is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

private theorem relCOSCtxAppendPath21 {i j r : Slot.{0}}
    {a b : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))}
    (p : S.matrixIncidence.Path i j ((a.map (relativeOldBlock21 S)).flatten))
    (q : S.matrixIncidence.Path j r ((b.map (relativeOldBlock21 S)).flatten)) :
    S.matrixIncidence.Path i r (((a ++ b).map (relativeOldBlock21 S)).flatten) := by
  simpa only [List.map_append, List.flatten_append] using FiniteTw.path_join p q

private theorem relCOSCtxAppendDegree21
    {a b : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))} {n m : ℤ}
    (h : rawCobBlockWeight21 a = n) (e : rawCobBlockWeight21 b = m) :
    rawCobBlockWeight21 (a ++ b) = n+m := by
  have he : rawCobBlockWeight21 (a ++ b) = rawCobBlockWeight21 a + rawCobBlockWeight21 b := by
    simp only [rawCobBlockWeight21, List.map_append, List.sum_append]
  rw [he,h,e]

theorem relativeCOSOrderedKernelWord_mulRightAtom21
    (i j r : Slot.{0}) (n m : ℤ) {x : relativeOrderedPositiveWordSupport21 S K i j n}
    (hx : RelativeCOSOrderedKernelWord21 S K i j n x)
    (cs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) (hn : cs ≠ [])
    (hp : S.matrixIncidence.Path j r ((cs.map (relativeOldBlock21 S)).flatten))
    (hd : rawCobBlockWeight21 cs = m) :
    RelativeCOSOrderedKernelWord21 S K i r (n+m)
      (relativeOrderedPositiveWordMul21 S K i j r n m x
        (relativeOrderedPositiveWordAtom21 S K j r m cs hn hp hd)) := by
  cases hx with
  | insertion t pre post hne hleft hright pins pdel dins ddel =>
    let u := relativeCOSLocalUnitBlock21 S t
    have h0 : pre ++ (post ++ cs) ≠ [] := by
      intro h
      have e : (pre ++ post) ++ cs = [] := by simpa only [List.append_assoc] using h
      exact hne (List.append_eq_nil_iff.mp e).1
    have hq := relCOSCtxAppendPath21 S hright hp
    have pI : S.matrixIncidence.Path i r
        (((pre ++ (u :: (post ++ cs))).map (relativeOldBlock21 S)).flatten) := by
      simpa only [u, List.append_assoc, List.cons_append] using relCOSCtxAppendPath21 S pins hp
    have pD : S.matrixIncidence.Path i r
        (((pre ++ (post ++ cs)).map (relativeOldBlock21 S)).flatten) := by
      simpa only [List.append_assoc] using relCOSCtxAppendPath21 S pdel hp
    have dI : rawCobBlockWeight21 (pre ++ (u :: (post ++ cs))) = n+m := by
      simpa only [u, List.append_assoc, List.cons_append] using relCOSCtxAppendDegree21 S dins hd
    have dD : rawCobBlockWeight21 (pre ++ (post ++ cs)) = n+m := by
      simpa only [List.append_assoc] using relCOSCtxAppendDegree21 S ddel hd
    let y := relativeOrderedPositiveWordAtom21 S K i r (n+m)
        (pre ++ (u :: (post ++ cs))) (fun h => List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp h).2) pI dI -
      relativeOrderedPositiveWordAtom21 S K i r (n+m) (pre ++ (post ++ cs)) h0 pD dD
    have hy : RelativeCOSOrderedKernelWord21 S K i r (n+m) y :=
      .insertion t pre (post ++ cs) h0 hleft hq pI pD dI dD
    refine Eq.mpr (congrArg (RelativeCOSOrderedKernelWord21 S K i r (n+m)) ?_) hy
    apply Subtype.ext
    change (word (k:=K) (pre ++ (u :: post)) - word (pre ++ post)) * word cs =
      word (pre ++ (u :: (post ++ cs))) - word (pre ++ (post ++ cs))
    simp only [sub_mul, ← word_append, List.append_assoc, List.cons_append]
  | high a b pre post hu hl p d =>
    have p' : S.matrixIncidence.Path i r
        (((pre ++ (b :: (post ++ cs))).map (relativeOldBlock21 S)).flatten) := by
      simpa only [List.append_assoc, List.cons_append] using relCOSCtxAppendPath21 S p hp
    have d' : rawCobBlockWeight21 (pre ++ (b :: (post ++ cs))) = n+m := by
      simpa only [List.append_assoc, List.cons_append] using relCOSCtxAppendDegree21 S d hd
    let y := relativeOrderedPositiveWordAtom21 S K i r (n+m) (pre ++ (b :: (post ++ cs)))
      (fun h => List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp h).2) p' d'
    have hy : RelativeCOSOrderedKernelWord21 S K i r (n+m) y :=
      .high a b pre (post ++ cs) hu hl p' d'
    refine Eq.mpr (congrArg (RelativeCOSOrderedKernelWord21 S K i r (n+m)) ?_) hy
    apply Subtype.ext
    change word (k:=K) (pre ++ (b :: post)) * word cs = word (pre ++ (b :: (post ++ cs)))
    simp only [← word_append, List.append_assoc, List.cons_append]

theorem relativeCOSOrderedKernelWord_mulLeftAtom21
    (i j r : Slot.{0}) (n m : ℤ) {x : relativeOrderedPositiveWordSupport21 S K j r m}
    (hx : RelativeCOSOrderedKernelWord21 S K j r m x)
    (cs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) (hn : cs ≠ [])
    (hp : S.matrixIncidence.Path i j ((cs.map (relativeOldBlock21 S)).flatten))
    (hd : rawCobBlockWeight21 cs = n) :
    RelativeCOSOrderedKernelWord21 S K i r (n+m)
      (relativeOrderedPositiveWordMul21 S K i j r n m
        (relativeOrderedPositiveWordAtom21 S K i j n cs hn hp hd) x) := by
  cases hx with
  | insertion t pre post hne hleft hright pins pdel dins ddel =>
    let u := relativeCOSLocalUnitBlock21 S t
    have h0 : (cs ++ pre) ++ post ≠ [] := by
      intro h
      have e : cs ++ (pre ++ post) = [] := by simpa only [List.append_assoc] using h
      exact hne (List.append_eq_nil_iff.mp e).2
    have hq := relCOSCtxAppendPath21 S hp hleft
    have pI : S.matrixIncidence.Path i r
        ((((cs ++ pre) ++ (u :: post)).map (relativeOldBlock21 S)).flatten) := by
      simpa only [u, List.append_assoc] using relCOSCtxAppendPath21 S hp pins
    have pD : S.matrixIncidence.Path i r
        ((((cs ++ pre) ++ post).map (relativeOldBlock21 S)).flatten) := by
      simpa only [List.append_assoc] using relCOSCtxAppendPath21 S hp pdel
    have dI : rawCobBlockWeight21 ((cs ++ pre) ++ (u :: post)) = n+m := by
      simpa only [u, List.append_assoc] using relCOSCtxAppendDegree21 S hd dins
    have dD : rawCobBlockWeight21 ((cs ++ pre) ++ post) = n+m := by
      simpa only [List.append_assoc] using relCOSCtxAppendDegree21 S hd ddel
    let y := relativeOrderedPositiveWordAtom21 S K i r (n+m)
        ((cs ++ pre) ++ (u :: post)) (fun h => List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp h).2) pI dI -
      relativeOrderedPositiveWordAtom21 S K i r (n+m) ((cs ++ pre) ++ post) h0 pD dD
    have hy : RelativeCOSOrderedKernelWord21 S K i r (n+m) y :=
      .insertion t (cs ++ pre) post h0 hq hright pI pD dI dD
    refine Eq.mpr (congrArg (RelativeCOSOrderedKernelWord21 S K i r (n+m)) ?_) hy
    apply Subtype.ext
    change word (k:=K) cs * (word (pre ++ (u :: post)) - word (pre ++ post)) =
      word ((cs ++ pre) ++ (u :: post)) - word ((cs ++ pre) ++ post)
    simp only [mul_sub, ← word_append, List.append_assoc]
  | high a b pre post hu hl p d =>
    have p' : S.matrixIncidence.Path i r
        ((((cs ++ pre) ++ (b :: post)).map (relativeOldBlock21 S)).flatten) := by
      simpa only [List.append_assoc] using relCOSCtxAppendPath21 S hp p
    have d' : rawCobBlockWeight21 ((cs ++ pre) ++ (b :: post)) = n+m := by
      simpa only [List.append_assoc] using relCOSCtxAppendDegree21 S hd d
    let y := relativeOrderedPositiveWordAtom21 S K i r (n+m) ((cs ++ pre) ++ (b :: post))
      (fun h => List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp h).2) p' d'
    have hy : RelativeCOSOrderedKernelWord21 S K i r (n+m) y :=
      .high a b (cs ++ pre) post hu hl p' d'
    refine Eq.mpr (congrArg (RelativeCOSOrderedKernelWord21 S K i r (n+m)) ?_) hy
    apply Subtype.ext
    change word (k:=K) cs * word (pre ++ (b :: post)) = word ((cs ++ pre) ++ (b :: post))
    simp only [← word_append, List.append_assoc]

#print axioms relativeCOSOrderedKernelWord_mulRightAtom21
#print axioms relativeCOSOrderedKernelWord_mulLeftAtom21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
