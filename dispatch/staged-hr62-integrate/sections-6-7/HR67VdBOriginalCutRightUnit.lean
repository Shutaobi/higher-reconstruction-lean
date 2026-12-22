import HigherReconstruction.HR67VdBOriginalCutZeroAssoc

/-! Right zero-length multiplication reads the scalar at the actual
terminal label. Retagging the word by n+0 does not change it. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

def vdBOriginalZeroSuffix {n : ℕ} (p : OriginalLengthWord q n) :
    OriginalLengthWord q (n+0) :=
  ⟨p.val, p.property.trans (Nat.add_zero n).symm⟩

private theorem vdBOriginalTake_length_self (w : List J) : w.take w.length = w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (List.cons a) ih

theorem vdBOriginalZeroSuffix_product {n : ℕ} (s : I → k)
    (x : OriginalLengthWord q n → k) (p : OriginalLengthWord q n) :
    originalNativeLengthProduct q x (vdBOriginalZeroScalar q s) (vdBOriginalZeroSuffix q p) =
      x p * s (originalWordFinish q n p) := by
  let p' := vdBOriginalZeroSuffix q p
  let c := vdBOriginalLengthCutAt q n 0 p'
  let u : {w : List J // q.Composable p.val.start w} := ⟨c.val.1.val.arrows, c.val.1.val.valid⟩
  let v : {w : List J // q.Composable p.val.start w} := ⟨p.val.arrows, p.val.valid⟩
  have htake : u.val = v.val :=
    (congrArg (fun d : ℕ => p.val.arrows.take d) p.property).symm.trans
      (vdBOriginalTake_length_self p.val.arrows)
  have hlist : u = v := Subtype.ext htake
  have hfirst : c.val.1 = p := by
    apply Subtype.ext
    exact congrArg (fun a : {w : List J // q.Composable p.val.start w} =>
      (⟨p.val.start, a.val, a.property⟩ : q.Path)) hlist
  have hstart : originalWordStart q 0 c.val.2 = originalWordFinish q n p :=
    c.property.symm.trans (congrArg (originalWordFinish q n) hfirst)
  calc
    _ = x c.val.1 * vdBOriginalZeroScalar q s c.val.2 :=
      vdBOriginalNativeLengthProduct_read_cut q n 0 x (vdBOriginalZeroScalar q s) p'
    _ = _ := by
      change x c.val.1 * s (originalWordStart q 0 c.val.2) = _
      rw [hfirst, hstart]

#print axioms vdBOriginalZeroSuffix_product
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
