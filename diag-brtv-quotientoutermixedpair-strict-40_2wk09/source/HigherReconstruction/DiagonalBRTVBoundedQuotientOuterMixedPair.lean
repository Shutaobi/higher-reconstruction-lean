import HigherReconstruction.DiagonalBRTVBoundedQuotientDTwo

/-! The actual length-one insertion is bilinear over the base field.
Keep the fixed homogeneous slot as a parameter of a typed linear map,
so the two native merge/Leibniz cancellations can be inserted without
rewriting dependent degree casts under a scalar. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private abbrev LFactor (q : ℤ) (i : OneIdx K) :=
  (block k K i.1.val 0 B (q+1-i.2) : Type (u+1))
private abbrev RFactor (i : OneIdx K) :=
  (block k K A 0 i.1.val i.2 : Type (u+1))

def insertOneOut (q : ℤ) (i : OneIdx K) (f : RFactor k K (A:=A) i) :
    LFactor k K (B:=B) q i →ₗ[k] (block k K A 1 B q : Type (u+1)) :=
  (layerIn k K 0 q i).comp ((TensorProduct.mk k _ _).flip f)

def insertOneIn (q : ℤ) (i : OneIdx K) (g : LFactor k K (B:=B) q i) :
    RFactor k K (A:=A) i →ₗ[k] (block k K A 1 B q : Type (u+1)) :=
  (layerIn k K 0 q i).comp (TensorProduct.mk k _ _ g)

theorem insertOneOut_pure (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2)) (f : Homogeneous A i.1.val i.2) :
    insertOneOut k K q i (ULift.up f) (ULift.up g) = onePure k K q i g f := rfl

theorem insertOneIn_pure (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2)) (f : Homogeneous A i.1.val i.2) :
    insertOneIn k K q i (ULift.up g) (ULift.up f) = onePure k K q i g f := rfl

/-- The native two-arrow Leibniz cancellation, inserted on the actual
remaining word. This covers the terms differentiating the two arrows
around the outer removed contraction; it excludes the third arrow's term. -/
theorem outerMixed_pair (q : ℤ) (i : OneIdx K) {Y : BoundedCoh R} {b c : ℤ}
    (e : (b+c)+1 = q+1-i.2)
    (g : Homogeneous Y B c) (h : Homogeneous i.1.val Y b)
    (f : Homogeneous A i.1.val i.2) :
    onePure k K q i
      (regrade e (delta (b+c) (degreeSign R c • compose g h))) f +
    (degreeSign k (c+1) •
      onePure k K q i (regrade (show b+(c+1) = q+1-i.2 by omega) (compose (delta c g) h)) f +
    (degreeSign k (c-1) * degreeSign k c) •
      onePure k K q i (regrade (show (b+1)+c = q+1-i.2 by omega) (compose g (delta b h))) f) = 0 := by
  let F := insertOneOut k K (A:=A) (B:=B) q i (ULift.up f)
  have hs (a : k) (v : LFactor k K (B:=B) q i) :
      (a • v : LFactor k K (B:=B) q i) = ULift.up (algebraMap k R a • v.down) := rfl
  have H := congrArg (fun v : Homogeneous i.1.val B ((b+c)+1) =>
    F (ULift.up (regrade e v))) (native_merge_cancellation g h)
  have hz' {p r : ℤ} (hr : p = r) :
      regrade hr (0 : Homogeneous i.1.val B p) = 0 := by
    subst r
    exact regrade_refl_word _
  have hz := hz' e
  simp only [regrade_add_word, regrade_smul_word, regrade_regrade_word, hz] at H
  rw [← insertOneOut_pure, ← insertOneOut_pure, ← insertOneOut_pure]
  change _ = 0
  rw [← map_smul F, ← map_smul F, ← map_add F, ← map_add F]
  simp only [hs, map_mul, algebraMap_degreeSign_word]
  exact H.trans (map_zero F)

#print axioms outerMixed_pair
#print axioms insertOneOut_pure
#print axioms insertOneIn_pure

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
