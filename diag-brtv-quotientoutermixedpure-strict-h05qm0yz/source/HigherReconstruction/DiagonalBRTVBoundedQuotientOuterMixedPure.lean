import HigherReconstruction.DiagonalBRTVBoundedQuotientOuterMixedLast

/-! The complete outer-merge part of the mixed square on a native
length-two pure input. The inner merge and positive output are separate. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private abbrev S (q : ℤ) : k := degreeSign k q

private theorem onePure_smul_outer (q : ℤ) (i : OneIdx K)
    (a : k) (g : Homogeneous i.1.val B (q+1-i.2)) (f : Homogeneous A i.1.val i.2) :
    onePure k K q i (algebraMap k R a • g) f = a • onePure k K q i g f := by
  rw [← insertOneOut_pure, ← insertOneOut_pure]
  let v : (block k K i.1.val 0 B (q+1-i.2) : Type (u+1)) := ULift.up g
  change insertOneOut k K q i (ULift.up f) (a • v) =
    a • insertOneOut k K q i (ULift.up f) v
  exact map_smul _ _ _

private theorem outer_tail_split (q : ℤ) (i : OneIdx K)
    (x : (block k K i.1.val 0 B (q+1-i.2) : Type (u+1)))
    (a : k) (v w : (block k K A 1 i.1.val i.2 : Type (u+1))) :
    outerMergeTwo k K q (layerIn k K 1 q i (x ⊗ₜ[k] (v + a • w))) =
      outerMergeTwo k K q (layerIn k K 1 q i (x ⊗ₜ[k] v)) +
      a • outerMergeTwo k K q (layerIn k K 1 q i (x ⊗ₜ[k] w)) := by
  let L := (outerMergeTwo k K (A:=A) (B:=B) q).comp
    ((layerIn k K 1 q i).comp (TensorProduct.mk k _ _ x))
  change L (v + a • w) = L v + a • L w
  rw [map_add, map_smul]

theorem outerMixed_pure (q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (h : Homogeneous j.1.val i.1.val (i.2+1-j.2)) (f : Homogeneous A j.1.val j.2) :
    let w := layerIn k K 1 q i (ULift.up g ⊗ₜ[k] onePure k K i.2 j h f)
    internalOne k K (q+1) (outerMergeTwo k K q w) +
      outerMergeTwo k K (q+1) (internalTwo k K q w) = 0 := by
  dsimp only
  let b := i.2+1-j.2
  let c := q+1-i.2
  let e : (b+c)+1 = ((q+1)+1)+1-j.2 := by dsimp [b,c]; omega
  have hp := outerMixed_pair k K (((q+1)+1)) j e g h f
  have hl := outerMixed_last k K q i j g h f
  have coef₁ : (q+1)+1-i.2 = c+1 := by dsimp [c]; omega
  have coef₂ : (q+1)+1-(i.2+1) = c := by dsimp [c]; omega
  have aux : algebraMap k R (S k c) = degreeSign R c := algebraMap_degreeSign_word k c
  rw [delta_smul, regrade_smul_word, ← aux, onePure_smul_outer] at hp
  rw [inner_pure, outerMergeTwo_read] at hl
  rw [internalTwo_read, internalOne_pure]
  rw [map_add, map_smul, outer_tail_split]
  rw [outerMergeTwo_read, map_smul, internalOne_pure,
    outerMergeTwo_read, outerMergeTwo_read, outerMergeTwo_read]
  simp only [delta_regrade_word, compose_regrade_outer_word, compose_regrade_inner_word,
    regrade_regrade_word, smul_add, smul_smul, ← mul_assoc]
  simp only [compose_regrade_outer_word, compose_regrade_inner_word,
    regrade_regrade_word, smul_smul] at hl
  rw [congrArg (degreeSign k) coef₁]
  rw [congrArg (degreeSign k) coef₂] at hl ⊢
  have H := congrArg₂ (fun a b : block k K A 1 B ((q+1)+1) => a+b) hp hl
  simp only [add_zero] at H
  convert H using 1 <;> abel

#print axioms outerMixed_pure

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
