import HigherReconstruction.HR67VdBOriginalNativeLengthProductCut

/-! Zero-left-length associativity on three actual native cuts.
The scalar is read at the original start vertex, and both positive
length factors keep the original split and the same suffix labels. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

def vdBOriginalZeroPrefix {n : ℕ} (p : OriginalLengthWord q n) :
    OriginalLengthWord q (0+n) :=
  ⟨p.val, p.property.trans (Nat.zero_add n).symm⟩

def vdBOriginalZeroScalar (s : I → k) : OriginalLengthWord q 0 → k :=
  fun p => s (originalWordStart q 0 p)

theorem vdBOriginalZeroPrefix_product {n : ℕ} (s : I → k) (x : OriginalLengthWord q n → k)
    (p : OriginalLengthWord q n) :
    originalNativeLengthProduct q (vdBOriginalZeroScalar q s) x (vdBOriginalZeroPrefix q p) =
      s (originalWordStart q n p) * x p := by
  let p₀ := vdBOriginalZeroPrefix q p
  let c := vdBOriginalLengthCutAt q 0 n p₀
  have hs : originalWordStart q 0 c.val.1 = originalWordStart q n p := rfl
  have ht : c.val.2 = p := by
    apply Subtype.ext
    rcases p with ⟨⟨i, w, hw⟩, hlen⟩
    rfl
  calc
    _ = vdBOriginalZeroScalar q s c.val.1 * x c.val.2 :=
      vdBOriginalNativeLengthProduct_read_cut q 0 n (vdBOriginalZeroScalar q s) x p₀
    _ = _ := by
      change s (originalWordStart q 0 c.val.1) * x c.val.2 = _
      rw [hs, ht]

theorem vdBOriginalNativeLengthProduct_zero_assoc_at (n m : ℕ) (s : I → k)
    (x : OriginalLengthWord q n → k) (y : OriginalLengthWord q m → k)
    (p : OriginalLengthWord q (n+m)) :
    let c := vdBOriginalLengthCutAt q n m p
    originalNativeLengthProduct q
        (fun l => originalNativeLengthProduct q (vdBOriginalZeroScalar q s) x
          (vdBOriginalZeroPrefix q l)) y p =
      s (originalWordStart q (n+m) p) * (x c.val.1 * y c.val.2) ∧
    originalNativeLengthProduct q (vdBOriginalZeroScalar q s) (originalNativeLengthProduct q x y)
        (vdBOriginalZeroPrefix q p) =
      s (originalWordStart q (n+m) p) * (x c.val.1 * y c.val.2) := by
  let c := vdBOriginalLengthCutAt q n m p
  let X : OriginalLengthWord q n → k := fun l =>
    originalNativeLengthProduct q (vdBOriginalZeroScalar q s) x (vdBOriginalZeroPrefix q l)
  have hs : originalWordStart q n c.val.1 = originalWordStart q (n+m) p :=
    (vdBOriginalLengthCutAt_read q n m p).1
  have hcut : originalNativeLengthProduct q x y p = x c.val.1 * y c.val.2 :=
    vdBOriginalNativeLengthProduct_read_cut q n m x y p
  constructor
  · change originalNativeLengthProduct q X y p = _
    calc
      _ = X c.val.1 * y c.val.2 := vdBOriginalNativeLengthProduct_read_cut q n m X y p
      _ = (s (originalWordStart q n c.val.1) * x c.val.1) * y c.val.2 :=
        congrArg (fun c₀ : k => c₀ * y c.val.2) (vdBOriginalZeroPrefix_product q s x c.val.1)
      _ = _ := by rw [hs, mul_assoc]
  · calc
      _ = s (originalWordStart q (n+m) p) * originalNativeLengthProduct q x y p :=
        vdBOriginalZeroPrefix_product q s (originalNativeLengthProduct q x y) p
      _ = _ := congrArg (fun c₀ : k => s (originalWordStart q (n+m) p) * c₀) hcut

#print axioms vdBOriginalZeroPrefix_product
#print axioms vdBOriginalNativeLengthProduct_zero_assoc_at
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
