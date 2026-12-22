import HigherReconstruction.DiagonalBRTVBoundedQuotientDTwo

/-! Length-zero output of the native length-two square on a nested pure tensor. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct
open BoundedCoh

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private theorem two_merge_signs (b c : ℤ) :
    degreeSign R c * degreeSign R (b+c) +
      (degreeSign R (c-1) * degreeSign R b) * degreeSign R c = 0 := by
  rw [degreeSign_pred_word]
  have e : degreeSign R (b+c) = degreeSign R b * degreeSign R c := by
    by_cases hb : b % 2 = 0 <;> by_cases hc : c % 2 = 0
    · have hs : (b+c) % 2 = 0 := by omega
      simp [degreeSign, hb, hc, hs]
    · have hs : (b+c) % 2 ≠ 0 := by omega
      simp [degreeSign, hb, hc, hs]
    · have hs : (b+c) % 2 ≠ 0 := by omega
      simp [degreeSign, hb, hc, hs]
    · have hs : (b+c) % 2 = 0 := by omega
      simp [degreeSign, hb, hc, hs]
  rw [e, neg_mul, neg_mul, ← mul_assoc, add_neg_cancel]

private theorem innerMergeTwo_read_smul (q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (h : Homogeneous j.1.val i.1.val (i.2+1-j.2)) (f : Homogeneous A j.1.val j.2) :
    innerMergeTwo k K q (layerIn k K 1 q i (ULift.up g ⊗ₜ[k] onePure k K i.2 j h f)) =
      (degreeSign k (q+1-i.2-1) * degreeSign k (i.2+1-j.2)) •
        onePure k K (q+1) (i.1,i.2+1)
          (regrade (show q+1-i.2 = (q+1)+1-(i.2+1) by omega) g)
          (regrade (show j.2+(i.2+1-j.2) = i.2+1 by omega) (compose h f)) := by
  rw [innerMergeTwo_pure, ← smul_smul]
  congr 1
  let v : (block k K A 0 i.1.val (i.2+1) : Type (u+1)) :=
    ULift.up (regrade (show j.2+(i.2+1-j.2) = i.2+1 by omega) (compose h f))
  have hv : (degreeSign k (i.2+1-j.2) • v :
      block k K A 0 i.1.val (i.2+1)) =
    ULift.up (algebraMap k R (degreeSign k (i.2+1-j.2)) •
      regrade (show j.2+(i.2+1-j.2) = i.2+1 by omega) (compose h f)) := rfl
  rw [← hv, TensorProduct.tmul_smul, map_smul]
  rfl

private abbrev Zero (d : ℤ) := (block k K A 0 B d : Type (u+1))
private def lowDown {d : ℤ} (z : Zero k K (A:=A) (B:=B) d) : Homogeneous A B d := z.down
private theorem lowDown_add {d : ℤ} (x y : Zero k K (A:=A) (B:=B) d) :
    lowDown k K (x+y) = lowDown k K x + lowDown k K y := rfl
private theorem lowDown_smul {d : ℤ} (a : k) (x : Zero k K (A:=A) (B:=B) d) :
    lowDown k K (a • x) = algebraMap k R a • lowDown k K x := rfl
private theorem lowDown_up {d : ℤ} (x : Homogeneous A B d) :
    lowDown k K (ULift.up x) = x := rfl
private theorem lowDown_zero {d : ℤ} :
    lowDown k K (0 : Zero k K (A:=A) (B:=B) d) = 0 := rfl

theorem squareTwoZero_pure (q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (h : Homogeneous j.1.val i.1.val (i.2+1-j.2)) (f : Homogeneous A j.1.val j.2) :
    mergeOne k K (q+1)
      (mergeTwo k K q (layerIn k K 1 q i (ULift.up g ⊗ₜ[k] onePure k K i.2 j h f))) = 0 := by
  apply ULift.ext
  change lowDown k K (_ : Zero k K (A:=A) (B:=B) ((q+1)+1)) = lowDown k K 0
  rw [mergeTwo, LinearMap.add_apply, map_add, outerMergeTwo_read, innerMergeTwo_read_smul,
    map_smul, map_smul, mergeOne_pure, mergeOne_pure]
  simp only [lowDown_add, lowDown_smul, lowDown_up, lowDown_zero, map_mul,
    algebraMap_degreeSign_word, compose_regrade_outer_word, compose_regrade_inner_word,
    regrade_regrade_word, smul_smul]
  rw [compose_assoc, regrade_regrade_word]
  rw [congrArg (degreeSign R) (show (q+1)+1-j.2 = (i.2+1-j.2)+(q+1-i.2) by omega),
    congrArg (degreeSign R) (show (q+1)+1-(i.2+1) = q+1-i.2 by omega)]
  rw [← add_smul, two_merge_signs, zero_smul]

#print axioms squareTwoZero_pure

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
