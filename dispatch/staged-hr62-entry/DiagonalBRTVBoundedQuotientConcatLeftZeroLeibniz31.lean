import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatWord31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatLeftZeroInternal31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatLeftZeroMerge31
import HigherReconstruction.DiagonalBRTVBoundedQuotientWordD31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

private def leftZeroWordDegreeLin31 {p q : ℤ} (ed : p = q) :
    (Word k K A C p : Type (u+1)) →ₗ[k] (Word k K A C q : Type (u+1)) := by
  subst q
  exact LinearMap.id

private theorem leftZeroWordDegreeLinCast31 {p q : ℤ} (ed : p = q) (x : Word k K A C p) :
    leftZeroWordDegreeLin31 k K ed x = cast (congrArg (Word k K A C) ed) x := by
  cases ed
  rfl

private theorem leftZeroWordDegreeLinWordIn31 (n : ℕ) {p q : ℤ} (ed : p = q)
    (x : (block k K A n C p : Type (u+1))) :
    leftZeroWordDegreeLin31 k K ed (wordIn k K n p x) =
      wordIn k K n q (concatBlockTransport31 k K (rfl : n=n) ed x) := by
  cases ed
  rfl

private theorem leftZeroConcatWordIn31 {q : ℤ} (g : Homogeneous B C q) (n : ℕ) (p : ℤ)
    (y : (block k K A n B p : Type (u+1))) :
    concatWord31 k K (A:=A) (B:=B) (C:=C) p q (zeroWord k K g) (wordIn k K n p y) =
      wordIn k K n (p+q) (postBlock31 k K (A:=A) g p n y) := by
  exact (concatWord31_wordIn_wordIn k K (A:=A) (B:=B) (C:=C) p q 0 n (ULift.up g) y).trans
    (congrArg (wordIn k K n (p+q)) (concatBlock31_zero k K p q n g y))

private theorem leftZeroWordD31 {q : ℤ} (g : Homogeneous B C q) :
    wordD31 k K (A:=B) (B:=C) q (zeroWord k K g) = zeroWord k K (delta q g) := by
  exact wordD31_wordIn_zero k K (A:=B) (B:=C) q (ULift.up g)

private theorem leftZeroLeibnizWordIn31 {q : ℤ} (g : Homogeneous B C q) (n : ℕ) (p : ℤ)
    (y : (block k K A n B p : Type (u+1))) :
    wordD31 k K (A:=A) (B:=C) (p+q)
      (concatWord31 k K p q (zeroWord k K g) (wordIn k K n p y)) =
    leftZeroWordDegreeLin31 k K (leftZeroOutDegree31 p q)
      (concatWord31 k K p (q+1) (zeroWord k K (delta q g)) (wordIn k K n p y)) +
    degreeSign k q • leftZeroWordDegreeLin31 k K (leftZeroInDegree31 p q)
      (concatWord31 k K (p+1) q (zeroWord k K g) (wordD31 k K (A:=A) (B:=B) p (wordIn k K n p y))) := by
  rw [leftZeroConcatWordIn31 k K g n p y]
  cases n with
  | zero =>
    rw [wordD31_wordIn_zero k K (A:=A) (B:=C)]
    rw [wordD31_wordIn_zero k K (A:=A) (B:=B)]
    simp only [leftZeroConcatWordIn31, leftZeroWordDegreeLinWordIn31]
    rw [leftZeroInternal31 k K g 0 p y, map_add, map_smul]
  | succ n =>
    rw [wordD31_wordIn_succ k K (A:=A) (B:=C), wordD31_wordIn_succ k K (A:=A) (B:=B)]
    simp only [map_add, leftZeroConcatWordIn31, leftZeroWordDegreeLinWordIn31]
    rw [leftZeroInternal31 k K g (n+1) p y, leftZeroMerge31 k K g n p y]
    simp only [map_add, map_smul, smul_add]
    ac_rfl

theorem concatWord31_leftZero_leibniz {q : ℤ} (g : Homogeneous B C q) (p : ℤ)
    (y : (Word k K A B p : Type (u+1))) :
    wordD31 k K (A:=A) (B:=C) (p+q) (concatWord31 k K p q (zeroWord k K g) y) =
      cast (congrArg (Word k K A C) (leftZeroOutDegree31 p q))
        (concatWord31 k K p (q+1) (wordD31 k K (A:=B) (B:=C) q (zeroWord k K g)) y) +
      degreeSign k q • cast (congrArg (Word k K A C) (leftZeroInDegree31 p q))
        (concatWord31 k K (p+1) q (zeroWord k K g) (wordD31 k K (A:=A) (B:=B) p y)) := by
  classical
  rw [leftZeroWordD31 k K g, ← leftZeroWordDegreeLinCast31, ← leftZeroWordDegreeLinCast31]
  let L := (wordD31 k K (A:=A) (B:=C) (p+q)).comp
    (concatWord31 k K (A:=A) (B:=B) (C:=C) p q (zeroWord k K g))
  let Do := (leftZeroWordDegreeLin31 k K (A:=A) (C:=C) (leftZeroOutDegree31 p q)).comp
    (concatWord31 k K (A:=A) (B:=B) (C:=C) p (q+1) (zeroWord k K (delta q g)))
  let Di := (leftZeroWordDegreeLin31 k K (A:=A) (C:=C) (leftZeroInDegree31 p q)).comp
    ((concatWord31 k K (A:=A) (B:=B) (C:=C) (p+1) q (zeroWord k K g)).comp (wordD31 k K (A:=A) (B:=B) p))
  have eq : L = Do + degreeSign k q • Di := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun n : ℕ => (block k K A n B p : Type (u+1)))
    intro n
    apply LinearMap.ext
    intro y₀
    exact leftZeroLeibnizWordIn31 k K g n p y₀
  exact LinearMap.congr_fun eq y

#print axioms concatWord31_leftZero_leibniz
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
