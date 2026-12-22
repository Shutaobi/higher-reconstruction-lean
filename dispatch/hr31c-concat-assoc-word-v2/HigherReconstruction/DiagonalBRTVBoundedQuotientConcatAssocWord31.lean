import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatWord31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatAssocAllBlocks31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C D : BoundedCoh R}

def concatWordTransport31 {p q : ℤ} (e : p = q) :
    (Word k K A B p : Type (u+1)) →ₗ[k] (Word k K A B q : Type (u+1)) := by
  subst q
  exact LinearMap.id

theorem concatWordTransport31_wordIn {n m : ℕ} {p q : ℤ} (en : n = m) (ed : p = q)
    (x : (block k K A n B p : Type (u+1))) :
    concatWordTransport31 k K ed (wordIn k K n p x) =
      wordIn k K m q (concatBlockTransport31 k K en ed x) := by
  cases en
  cases ed
  rfl

theorem concatWord31_assoc_wordIn (p q t : ℤ) (n m l : ℕ)
    (z : (block k K C l D t : Type (u+1))) (y : (block k K B m C q : Type (u+1)))
    (x : (block k K A n B p : Type (u+1))) :
    concatWord31 k K (A:=A) (B:=B) (C:=D) p (q+t)
      (concatWord31 k K (A:=B) (B:=C) (C:=D) q t (wordIn k K l t z) (wordIn k K m q y))
      (wordIn k K n p x) =
    concatWordTransport31 k K (add_assoc p q t)
      (concatWord31 k K (A:=A) (B:=C) (C:=D) (p+q) t (wordIn k K l t z)
        (concatWord31 k K (A:=A) (B:=B) (C:=C) p q (wordIn k K m q y) (wordIn k K n p x))) := by
  rw [concatWord31_wordIn_wordIn k K (A:=B) (B:=C) (C:=D) q t l m z y]
  rw [concatWord31_wordIn_wordIn k K (A:=A) (B:=B) (C:=D) p (q+t) (m+l) n]
  rw [concatWord31_wordIn_wordIn k K (A:=A) (B:=B) (C:=C) p q m n y x]
  rw [concatWord31_wordIn_wordIn k K (A:=A) (B:=C) (C:=D) (p+q) t l (n+m)]
  rw [concatWordTransport31_wordIn k K (A:=A) (B:=D) (Nat.add_assoc n m l) (add_assoc p q t)]
  exact congrArg (wordIn k K (A:=A) (B:=D) (n+(m+l)) (p+(q+t)))
    (concatAssocOnBlocks31_all k K (A:=A) (B:=B) (C:=C) (D:=D) p q t n m l z y x)

theorem concatWord31_assoc (p q t : ℤ)
    (z : (Word k K C D t : Type (u+1))) (y : (Word k K B C q : Type (u+1)))
    (x : (Word k K A B p : Type (u+1))) :
    concatWord31 k K (A:=A) (B:=B) (C:=D) p (q+t)
      (concatWord31 k K (A:=B) (B:=C) (C:=D) q t z y) x =
    concatWordTransport31 k K (add_assoc p q t)
      (concatWord31 k K (A:=A) (B:=C) (C:=D) (p+q) t z
        (concatWord31 k K (A:=A) (B:=B) (C:=C) p q y x)) := by
  classical
  let F := concatWord31 k K (A:=A) (B:=B) (C:=D) p (q+t)
  let G := concatWord31 k K (A:=B) (B:=C) (C:=D) q t
  let H := concatWord31 k K (A:=A) (B:=C) (C:=D) (p+q) t
  let I := concatWord31 k K (A:=A) (B:=B) (C:=C) p q
  let T := concatWordTransport31 k K (A:=A) (B:=D) (add_assoc p q t)
  have hz : (F.flip x).comp (G.flip y) = T.comp (H.flip (I y x)) := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun j : ℕ => (block k K C j D t : Type (u+1)))
    intro l
    apply LinearMap.ext
    intro z₀
    let Z := wordIn k K (A:=C) (B:=D) l t z₀
    have hy : (F.flip x).comp (G Z) = (T.comp (H Z)).comp (I.flip x) := by
      apply DirectSum.linearMap_ext (R:=k)
        (M:=fun j : ℕ => (block k K B j C q : Type (u+1)))
      intro m
      apply LinearMap.ext
      intro y₀
      let Y := wordIn k K (A:=B) (B:=C) m q y₀
      have hx : F (G Z Y) = (T.comp (H Z)).comp (I Y) := by
        apply DirectSum.linearMap_ext (R:=k)
          (M:=fun j : ℕ => (block k K A j B p : Type (u+1)))
        intro n
        apply LinearMap.ext
        intro x₀
        exact concatWord31_assoc_wordIn k K p q t n m l z₀ y₀ x₀
      exact LinearMap.congr_fun hx x
    exact LinearMap.congr_fun hy y
  exact LinearMap.congr_fun hz z

#print axioms concatWordTransport31
#print axioms concatWordTransport31_wordIn
#print axioms concatWord31_assoc_wordIn
#print axioms concatWord31_assoc
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
