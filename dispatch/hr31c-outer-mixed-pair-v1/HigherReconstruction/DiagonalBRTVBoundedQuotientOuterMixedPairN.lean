import HigherReconstruction.DiagonalBRTVBoundedQuotientInnerMergeTwo

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}
private abbrev MixedHeadN (Q : ℤ) (j : OneIdx K) :=
  (block k K j.1.val 0 B (Q+1-j.2) : Type (u+1))

theorem outerMixed_pairN (n : ℕ) (Q : ℤ) (j : OneIdx K) {Y : BoundedCoh R} {b c : ℤ}
    (e : (b+c)+1 = Q+1-j.2)
    (g : Homogeneous Y B c) (h : Homogeneous j.1.val Y b)
    (v : (block k K A n j.1.val j.2 : Type (u+1))) :
    degreeSign k c • layerIn k K (A:=A) (B:=B) n Q j
      (ULift.up (regrade e (delta (b+c) (compose g h))) ⊗ₜ[k] v) +
    (degreeSign k (c+1) • layerIn k K (A:=A) (B:=B) n Q j
      (ULift.up (regrade (show b+(c+1) = Q+1-j.2 by omega) (compose (delta c g) h)) ⊗ₜ[k] v) +
    (degreeSign k (c-1) * degreeSign k c) • layerIn k K (A:=A) (B:=B) n Q j
      (ULift.up (regrade (show (b+1)+c = Q+1-j.2 by omega) (compose g (delta b h))) ⊗ₜ[k] v)) = 0 := by
  let F : MixedHeadN k K (B:=B) Q j →ₗ[k] (block k K A (n+1) B Q : Type (u+1)) :=
    (layerIn k K (A:=A) (B:=B) n Q j).comp ((TensorProduct.mk k _ _).flip v)
  have hs (a : k) (x : MixedHeadN k K (B:=B) Q j) :
      (a • x : MixedHeadN k K (B:=B) Q j) = ULift.up (algebraMap k R a • x.down) := rfl
  have H := congrArg (fun x : Homogeneous j.1.val B ((b+c)+1) =>
    F (ULift.up (regrade e x))) (native_merge_cancellation g h)
  have hz' {p r : ℤ} (hr : p = r) : regrade hr (0 : Homogeneous j.1.val B p) = 0 := by
    subst r
    exact regrade_refl_word _
  have hz := hz' e
  simp only [delta_smul, regrade_add_word, regrade_smul_word, regrade_regrade_word, hz] at H
  change degreeSign k c • F (ULift.up (regrade e (delta (b+c) (compose g h)))) +
    (degreeSign k (c+1) • F
      (ULift.up (regrade (show b+(c+1) = Q+1-j.2 by omega) (compose (delta c g) h))) +
    (degreeSign k (c-1) * degreeSign k c) • F
      (ULift.up (regrade (show (b+1)+c = Q+1-j.2 by omega) (compose g (delta b h))))) = 0
  rw [← map_smul F, ← map_smul F, ← map_smul F, ← map_add F, ← map_add F]
  simp only [hs, map_mul, algebraMap_degreeSign_word]
  exact H.trans (map_zero F)

#print axioms outerMixed_pairN
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
