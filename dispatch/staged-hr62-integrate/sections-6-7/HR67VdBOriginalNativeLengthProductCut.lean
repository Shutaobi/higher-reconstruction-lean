import HigherReconstruction.HR67GZUniquePrefixCutSum
import HigherReconstruction.HR67VdBOriginalLengthCutAt
import HigherReconstruction.HR67GZOriginalNativeLengthProduct
import HigherReconstruction.GZLiteralVertexClosure

/-! The coefficient of the actual homogeneous native product at one
original length-(n+m) word. The suffix is evaluated at the terminal
label of the actual prefix. This does not assert multiplication on an
independently chosen tensor completion. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open CompletedPathProduct (sumCuts sumCuts_only_prefixLength)

universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

theorem vdBOriginalNativeLengthProduct_read_cut (n m : ℕ)
    (x : OriginalLengthWord q n → k) (y : OriginalLengthWord q m → k)
    (p : OriginalLengthWord q (n+m)) :
    let c := vdBOriginalLengthCutAt q n m p
    originalNativeLengthProduct q x y p = x c.val.1 * y c.val.2 := by
  let c := vdBOriginalLengthCutAt q n m p
  let X : q.Path → k := originalLengthZeroExtend q n x
  let Y : q.Path → k := originalLengthZeroExtend q m y
  let term : List J → List J → k := fun l r =>
    full q X p.val.start l * full q Y (finish q p.val.start l) r
  have hn : n ≤ p.val.arrows.length := by
    have hlen := p.property
    omega
  have hoff (l r : List J) (_ : l ++ r = p.val.arrows) (hl : l.length ≠ n) :
      term l r = 0 := by
    have h0 : full q X p.val.start l = 0 := by
      unfold full
      split
      · exact dif_neg hl
      · rfl
    change full q X p.val.start l * full q Y (finish q p.val.start l) r = 0
    rw [h0, zero_mul]
  have hcut : c.val.1.val.start = p.val.start ∧
      c.val.1.val.arrows = p.val.arrows.take n ∧
      c.val.2.val.start = finish q p.val.start (p.val.arrows.take n) ∧
      c.val.2.val.arrows = p.val.arrows.drop n :=
    vdBOriginalLengthCutAt_read q n m p
  rcases hcut with ⟨hstart, hprefix, hmid, hsuffix⟩
  have hfinish : finish q p.val.start c.val.1.val.arrows = c.val.2.val.start :=
    (congrArg (finish q p.val.start) hprefix).trans hmid.symm
  have hx : full q X c.val.1.val.start c.val.1.val.arrows = x c.val.1 :=
    (Literal.VertexClosure.full_path_eval (q:=q) X c.val.1.val).trans
      (originalLengthZeroExtend_read q n x c.val.1)
  have hy : full q Y c.val.2.val.start c.val.2.val.arrows = y c.val.2 :=
    (Literal.VertexClosure.full_path_eval (q:=q) Y c.val.2.val).trans
      (originalLengthZeroExtend_read q m y c.val.2)
  change originalNativeLengthProduct q x y p = x c.val.1 * y c.val.2
  calc
    _ = sumCuts term p.val.arrows := rfl
    _ = term (p.val.arrows.take n) (p.val.arrows.drop n) :=
      sumCuts_only_prefixLength n p.val.arrows term hn hoff
    _ = term c.val.1.val.arrows c.val.2.val.arrows := by rw [hprefix, hsuffix]
    _ = _ := by
      change full q X p.val.start c.val.1.val.arrows *
        full q Y (finish q p.val.start c.val.1.val.arrows) c.val.2.val.arrows = _
      rw [hfinish, ← hstart, hx, hy]

#print axioms vdBOriginalNativeLengthProduct_read_cut
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
