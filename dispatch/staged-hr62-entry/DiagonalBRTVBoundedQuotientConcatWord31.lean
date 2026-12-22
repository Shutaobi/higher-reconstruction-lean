import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatBlock31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

private def concatWordPiece31 (p q : ℤ) (m n : ℕ) :
    (block k K B m C q : Type (u+1)) →ₗ[k] (block k K A n B p : Type (u+1)) →ₗ[k]
      (Word k K A C (p+q) : Type (u+1)) :=
  (concatBlock31 k K A B m C n p q).compr₂ (wordIn k K (A:=A) (B:=C) (n+m) (p+q))

private def concatWordRow31 (p q : ℤ) (m : ℕ) :
    (block k K B m C q : Type (u+1)) →ₗ[k] (Word k K A B p : Type (u+1)) →ₗ[k]
      (Word k K A C (p+q) : Type (u+1)) := by
  classical
  exact (DirectSum.toModule k ℕ _ (fun n => (concatWordPiece31 k K (A:=A) (B:=B) (C:=C) p q m n).flip)).flip

def concatWord31 (p q : ℤ) :
    (Word k K B C q : Type (u+1)) →ₗ[k] (Word k K A B p : Type (u+1)) →ₗ[k]
      (Word k K A C (p+q) : Type (u+1)) := by
  classical
  exact DirectSum.toModule k ℕ _ (concatWordRow31 k K (A:=A) (B:=B) (C:=C) p q)

theorem concatWord31_wordIn_wordIn (p q : ℤ) (m n : ℕ)
    (y : (block k K B m C q : Type (u+1))) (x : (block k K A n B p : Type (u+1))) :
    concatWord31 k K p q (wordIn k K m q y) (wordIn k K n p x) =
      wordIn k K (n+m) (p+q) (concatBlock31 k K A B m C n p q y x) := by
  classical
  calc
    _ = concatWordRow31 k K p q m y (wordIn k K n p x) :=
      LinearMap.congr_fun
        (DirectSum.toModule_lof (R:=k) (M:=fun j : ℕ => (block k K B j C q : Type (u+1)))
          (φ:=concatWordRow31 k K (A:=A) (B:=B) (C:=C) p q) m y) (wordIn k K n p x)
    _ = concatWordPiece31 k K p q m n y x := by
      change
        (DirectSum.toModule k ℕ (fun j : ℕ => (block k K A j B p : Type (u+1)))
          (fun j => (concatWordPiece31 k K (A:=A) (B:=B) (C:=C) p q m j).flip))
          (wordIn k K n p x) y = (concatWordPiece31 k K p q m n).flip x y
      exact LinearMap.congr_fun
        (DirectSum.toModule_lof (R:=k) (M:=fun j : ℕ => (block k K A j B p : Type (u+1)))
          (φ:=fun j => (concatWordPiece31 k K (A:=A) (B:=B) (C:=C) p q m j).flip) n x) y
    _ = _ := rfl

#print axioms concatWord31
#print axioms concatWord31_wordIn_wordIn
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
