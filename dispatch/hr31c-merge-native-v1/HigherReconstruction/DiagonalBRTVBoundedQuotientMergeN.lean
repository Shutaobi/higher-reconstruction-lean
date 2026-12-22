import HigherReconstruction.DiagonalBRTVBoundedQuotientOuterMergeN

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

abbrev LowerTail (A : BoundedCoh R) (n : ℕ) :=
  ∀ (X : BoundedCoh R) (q : ℤ),
    (block k K A (n+1) X q : Type (u+1)) →ₗ[k] (block k K A n X (q+1) : Type (u+1))
private abbrev MHead (X Y : BoundedCoh R) (p : ℤ) := (block k K X 0 Y p : Type (u+1))
private abbrev MSlice (n : ℕ) (q : ℤ) (i : OneIdx K) :=
  MHead k K i.1.val B (q+1-i.2) ⊗[k] (block k K A n i.1.val i.2 : Type (u+1))
private theorem mshift_eq (q r : ℤ) : q+1-r = (q+1)+1-(r+1) := by omega
private def mshift {p r : ℤ} (e : p = r) : MHead k K A B p →ₗ[k] MHead k K A B r := by
  subst r
  exact LinearMap.id
private theorem mshift_up {p r : ℤ} (e : p = r) (g : Homogeneous A B p) :
    mshift k K e (ULift.up g) = ULift.up (regrade e g) := by
  subst r
  rfl
private def innerMergeSliceN (n : ℕ) (L : LowerTail k K A n) (q : ℤ) (i : OneIdx K) :
    MSlice k K (A:=A) (B:=B) (n+1) q i →ₗ[k] (block k K A (n+1) B (q+1) : Type (u+1)) :=
  degreeSign k (q+1-i.2-1) •
    (layerIn k K (A:=A) (B:=B) n (q+1) (i.1,i.2+1)).comp
      (TensorProduct.map (mshift k K (mshift_eq q i.2)) (L i.1.val i.2))
def innerMergeSuccN (n : ℕ) (L : LowerTail k K A n) (q : ℤ) :
    (block k K A (n+2) B q : Type (u+1)) →ₗ[k] (block k K A (n+1) B (q+1) : Type (u+1)) := by
  classical
  exact DirectSum.toModule k (OneIdx K) _ (innerMergeSliceN k K (A:=A) (B:=B) n L q)
theorem innerMergeSuccN_read (n : ℕ) (L : LowerTail k K A n) (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (v : (block k K A (n+1) i.1.val i.2 : Type (u+1))) :
    innerMergeSuccN k K n L q (layerIn k K (A:=A) (B:=B) (n+1) q i (ULift.up g ⊗ₜ[k] v)) =
      degreeSign k (q+1-i.2-1) • layerIn k K (A:=A) (B:=B) n (q+1) (i.1,i.2+1)
        (ULift.up (regrade (mshift_eq q i.2) g) ⊗ₜ[k] L i.1.val i.2 v) := by
  classical
  calc
    _ = innerMergeSliceN k K n L q i (ULift.up g ⊗ₜ[k] v) :=
      DirectSum.toModule_lof (R:=k) (M:=MSlice k K (A:=A) (B:=B) (n+1) q)
        (φ:=innerMergeSliceN k K n L q) i (ULift.up g ⊗ₜ[k] v)
    _ = _ := by
      simp only [innerMergeSliceN, LinearMap.smul_apply, LinearMap.comp_apply,
        TensorProduct.map_tmul, mshift_up]
def mergeN (A : BoundedCoh R) (n : ℕ) : LowerTail k K A n :=
  Nat.rec (motive := fun m => LowerTail k K A m)
    (fun X q => mergeOne k K (A:=A) (B:=X) q)
    (fun m L X q => outerMergeN k K (A:=A) (B:=X) m q + innerMergeSuccN k K (A:=A) (B:=X) m L q) n

theorem mergeN_succ (n : ℕ) (q : ℤ) :
    mergeN k K A (n+1) B q = outerMergeN k K (A:=A) (B:=B) n q +
      innerMergeSuccN k K (A:=A) (B:=B) n (mergeN k K A n) q := rfl

#print axioms innerMergeSuccN_read
#print axioms mergeN
#print axioms mergeN_succ
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
