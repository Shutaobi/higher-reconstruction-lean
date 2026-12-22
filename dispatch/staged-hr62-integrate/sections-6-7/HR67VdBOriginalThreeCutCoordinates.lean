import HigherReconstruction.HR67VdBOriginalThreeCutFactors
import HigherReconstruction.HR67VdBOriginalNativeLengthProductCut

/-! Both three-factor native products read the same three original
factors, not just an abstract associativity identity. The right word
is the same path with its length retagged by Nat.add_assoc. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

theorem vdBOriginalThreeCut_native_coefficients (n m r : ℕ)
    (x : OriginalLengthWord q n → k) (y : OriginalLengthWord q m → k)
    (z : OriginalLengthWord q r → k) (p : OriginalLengthWord q ((n+m)+r)) :
    let t := vdBOriginalThreeCutLeft q n m r p
    originalNativeLengthProduct q (originalNativeLengthProduct q x y) z p =
      (x t.1 * y t.2.1) * z t.2.2 ∧
    originalNativeLengthProduct q x (originalNativeLengthProduct q y z)
        (vdBOriginalPathAddAssoc q n m r p) =
      x t.1 * (y t.2.1 * z t.2.2) := by
  let c := vdBOriginalLengthCutAt q (n+m) r p
  let d := vdBOriginalLengthCutAt q n m c.val.1
  let p' := vdBOriginalPathAddAssoc q n m r p
  let e := vdBOriginalLengthCutAt q n (m+r) p'
  let f := vdBOriginalLengthCutAt q m r e.val.2
  have h : (e.val.1, (f.val.1,f.val.2)) = (d.val.1, (d.val.2,c.val.2)) :=
    vdBOriginalThreeCut_factors q n m r p
  have ha : e.val.1 = d.val.1 :=
    congrArg (fun t : OriginalLengthWord q n × (OriginalLengthWord q m × OriginalLengthWord q r) => t.1) h
  have hb : f.val.1 = d.val.2 :=
    congrArg (fun t : OriginalLengthWord q n × (OriginalLengthWord q m × OriginalLengthWord q r) => t.2.1) h
  have hc : f.val.2 = c.val.2 :=
    congrArg (fun t : OriginalLengthWord q n × (OriginalLengthWord q m × OriginalLengthWord q r) => t.2.2) h
  constructor
  · change originalNativeLengthProduct q (originalNativeLengthProduct q x y) z p =
      (x d.val.1 * y d.val.2) * z c.val.2
    calc
      _ = originalNativeLengthProduct q x y c.val.1 * z c.val.2 :=
        vdBOriginalNativeLengthProduct_read_cut q (n+m) r (originalNativeLengthProduct q x y) z p
      _ = _ := congrArg (fun t : k => t * z c.val.2)
        (vdBOriginalNativeLengthProduct_read_cut q n m x y c.val.1)
  · change originalNativeLengthProduct q x (originalNativeLengthProduct q y z) p' =
      x d.val.1 * (y d.val.2 * z c.val.2)
    calc
      _ = x e.val.1 * originalNativeLengthProduct q y z e.val.2 :=
        vdBOriginalNativeLengthProduct_read_cut q n (m+r) x (originalNativeLengthProduct q y z) p'
      _ = x e.val.1 * (y f.val.1 * z f.val.2) :=
        congrArg (fun t : k => x e.val.1 * t)
          (vdBOriginalNativeLengthProduct_read_cut q m r y z e.val.2)
      _ = _ := by rw [ha, hb, hc]

#print axioms vdBOriginalThreeCut_native_coefficients
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
