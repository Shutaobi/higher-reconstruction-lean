import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatWord31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatRightZeroInternal31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatRightZeroMerge31
import HigherReconstruction.DiagonalBRTVBoundedQuotientWordD31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

private def rightZeroWordDegreeLin31 {p q : ℤ} (ed : p = q) :
    (Word k K A C p : Type (u+1)) →ₗ[k] (Word k K A C q : Type (u+1)) := by
  subst q
  exact LinearMap.id

private theorem rightZeroWordDegreeLinCast31 {p q : ℤ} (ed : p = q) (x : Word k K A C p) :
    rightZeroWordDegreeLin31 k K ed x = cast (congrArg (Word k K A C) ed) x := by
  cases ed
  rfl

private theorem rightZeroWordDegreeLinWordIn31 {n m : ℕ} {p q : ℤ} (en : n = m) (ed : p = q)
    (x : (block k K A n C p : Type (u+1))) :
    rightZeroWordDegreeLin31 k K ed (wordIn k K n p x) =
      wordIn k K m q (concatBlockTransport31 k K en ed x) := by
  cases en
  cases ed
  rfl

private theorem rightZeroConcatWordIn31 {p : ℤ} (f : Homogeneous A B p) (n : ℕ) (q : ℤ)
    (y : (block k K B n C q : Type (u+1))) :
    concatWord31 k K (A:=A) (B:=B) (C:=C) p q (wordIn k K n q y) (zeroWord k K f) =
      wordIn k K n (p+q) (rightZeroBlock31 k K f n q y) := by
  change concatWord31 k K (A:=A) (B:=B) (C:=C) p q (wordIn k K n q y) (wordIn k K 0 p (ULift.up f)) = _
  rw [concatWord31_wordIn_wordIn k K (A:=A) (B:=B) (C:=C) p q n 0 y (ULift.up f)]
  exact rightZeroWordDegreeLinWordIn31 k K (A:=A) (C:=C) (Nat.zero_add n) (rfl : p+q=p+q)
    (concatBlock31 k K A B n C 0 p q y (ULift.up f))

private theorem rightZeroWordD31 {p : ℤ} (f : Homogeneous A B p) :
    wordD31 k K (A:=A) (B:=B) p (zeroWord k K f) = zeroWord k K (delta p f) := by
  exact wordD31_wordIn_zero k K (A:=A) (B:=B) p (ULift.up f)

private theorem rightZeroLeibnizWordIn31 {p : ℤ} (f : Homogeneous A B p) (n : ℕ) (q : ℤ)
    (y : (block k K B n C q : Type (u+1))) :
    wordD31 k K (A:=A) (B:=C) (p+q)
      (concatWord31 k K p q (wordIn k K n q y) (zeroWord k K f)) =
    rightZeroWordDegreeLin31 k K (rightZeroInternalLeftDegree31 p q)
      (concatWord31 k K p (q+1) (wordD31 k K (A:=B) (B:=C) q (wordIn k K n q y)) (zeroWord k K f)) +
    degreeSign k q • rightZeroWordDegreeLin31 k K (rightZeroInternalRightDegree31 p q)
      (concatWord31 k K (p+1) q (wordIn k K n q y) (zeroWord k K (delta p f))) := by
  rw [rightZeroConcatWordIn31 k K f n q y]
  cases n with
  | zero =>
    rw [wordD31_wordIn_zero k K (A:=A) (B:=C)]
    rw [wordD31_wordIn_zero k K (A:=B) (B:=C)]
    simp only [rightZeroConcatWordIn31,
      rightZeroWordDegreeLinWordIn31 k K (A:=A) (C:=C) (rfl : (0:ℕ)=0)]
    rw [rightZeroInternal31 k K (C:=C) f 0 q y, map_add, map_smul]
  | succ n =>
    rw [wordD31_wordIn_succ k K (A:=A) (B:=C), wordD31_wordIn_succ k K (A:=B) (B:=C)]
    simp only [map_add, LinearMap.add_apply]
    rw [rightZeroConcatWordIn31 k K (C:=C) f (n+1) (q+1) (internalN k K B (n+1) C q y)]
    rw [rightZeroConcatWordIn31 k K (C:=C) f n (q+1) (mergeN k K B n C q y)]
    rw [rightZeroConcatWordIn31 k K (C:=C) (delta p f) (n+1) q y]
    rw [rightZeroWordDegreeLinWordIn31 k K (A:=A) (C:=C) (rfl : n+1=n+1) (rightZeroInternalLeftDegree31 p q)]
    rw [rightZeroWordDegreeLinWordIn31 k K (A:=A) (C:=C) (rfl : n=n) (rightZeroInternalLeftDegree31 p q)]
    rw [rightZeroWordDegreeLinWordIn31 k K (A:=A) (C:=C) (rfl : n+1=n+1) (rightZeroInternalRightDegree31 p q)]
    rw [rightZeroInternal31 k K (C:=C) f (n+1) q y, rightZeroMerge31 k K (C:=C) f n q y]
    simp only [map_add, map_smul]
    ac_rfl

theorem concatWord31_rightZero_leibniz {p : ℤ} (f : Homogeneous A B p) (q : ℤ)
    (y : (Word k K B C q : Type (u+1))) :
    wordD31 k K (A:=A) (B:=C) (p+q) (concatWord31 k K p q y (zeroWord k K f)) =
      cast (congrArg (Word k K A C) (rightZeroInternalLeftDegree31 p q))
        (concatWord31 k K p (q+1) (wordD31 k K (A:=B) (B:=C) q y) (zeroWord k K f)) +
      degreeSign k q • cast (congrArg (Word k K A C) (rightZeroInternalRightDegree31 p q))
        (concatWord31 k K (p+1) q y (wordD31 k K (A:=A) (B:=B) p (zeroWord k K f))) := by
  classical
  rw [rightZeroWordD31 k K f, ← rightZeroWordDegreeLinCast31, ← rightZeroWordDegreeLinCast31]
  let L := (wordD31 k K (A:=A) (B:=C) (p+q)).comp
    ((concatWord31 k K (A:=A) (B:=B) (C:=C) p q).flip (zeroWord k K f))
  let Dl := (rightZeroWordDegreeLin31 k K (A:=A) (C:=C) (rightZeroInternalLeftDegree31 p q)).comp
    (((concatWord31 k K (A:=A) (B:=B) (C:=C) p (q+1)).flip (zeroWord k K f)).comp
      (wordD31 k K (A:=B) (B:=C) q))
  let Dr := (rightZeroWordDegreeLin31 k K (A:=A) (C:=C) (rightZeroInternalRightDegree31 p q)).comp
    ((concatWord31 k K (A:=A) (B:=B) (C:=C) (p+1) q).flip (zeroWord k K (delta p f)))
  have eq : L = Dl + degreeSign k q • Dr := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun n : ℕ => (block k K B n C q : Type (u+1)))
    intro n
    apply LinearMap.ext
    intro y₀
    exact rightZeroLeibnizWordIn31 k K f n q y₀
  exact LinearMap.congr_fun eq y

#print axioms concatWord31_rightZero_leibniz
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
