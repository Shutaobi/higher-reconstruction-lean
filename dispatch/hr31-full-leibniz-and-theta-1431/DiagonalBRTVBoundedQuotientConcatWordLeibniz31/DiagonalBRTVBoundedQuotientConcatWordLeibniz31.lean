import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatWord31
import HigherReconstruction.DiagonalBRTVBoundedQuotientWordD31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatInternalLeibnizAll31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatMergeLeibnizAll31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatLeftZeroLeibniz31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatRightZeroLeibniz31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

private def wordLeibnizCast31 {p q : ℤ} (ed : p = q) :
    (Word k K A C p : Type (u+1)) →ₗ[k] (Word k K A C q : Type (u+1)) := by
  subst q
  exact LinearMap.id

private theorem wordLeibnizCast31_cast {p q : ℤ} (ed : p = q) (x : Word k K A C p) :
    wordLeibnizCast31 k K ed x = cast (congrArg (Word k K A C) ed) x := by
  cases ed
  rfl

private theorem wordLeibnizCast31_wordIn {n m : ℕ} {p q : ℤ} (en : n = m) (ed : p = q)
    (x : (block k K A n C p : Type (u+1))) :
    wordLeibnizCast31 k K ed (wordIn k K n p x) =
      wordIn k K m q (concatBlockTransport31 k K en ed x) := by
  cases en
  cases ed
  rfl

private theorem concatWordLeibniz31_wordIn (p q : ℤ) (n m : ℕ)
    (y : (block k K B m C q : Type (u+1))) (x : (block k K A n B p : Type (u+1))) :
    wordD31 k K (A:=A) (B:=C) (p+q)
      (concatWord31 k K p q (wordIn k K m q y) (wordIn k K n p x)) =
    wordLeibnizCast31 k K (concatInternalLeftDegree31 p q)
      (concatWord31 k K p (q+1) (wordD31 k K (A:=B) (B:=C) q (wordIn k K m q y)) (wordIn k K n p x)) +
    degreeSign k q • wordLeibnizCast31 k K (concatInternalRightDegree31 p q)
      (concatWord31 k K (p+1) q (wordIn k K m q y) (wordD31 k K (A:=A) (B:=B) p (wordIn k K n p x))) := by
  cases m with
  | zero =>
    cases y with
    | up g =>
      rw [wordLeibnizCast31_cast k K (A:=A) (C:=C) (concatInternalLeftDegree31 p q),
        wordLeibnizCast31_cast k K (A:=A) (C:=C) (concatInternalRightDegree31 p q)]
      exact concatWord31_leftZero_leibniz k K (A:=A) (B:=B) (C:=C) g p (wordIn k K n p x)
  | succ m =>
    cases n with
    | zero =>
      cases x with
      | up f =>
        rw [wordLeibnizCast31_cast k K (A:=A) (C:=C) (concatInternalLeftDegree31 p q),
          wordLeibnizCast31_cast k K (A:=A) (C:=C) (concatInternalRightDegree31 p q)]
        exact concatWord31_rightZero_leibniz k K (A:=A) (B:=B) (C:=C) f q (wordIn k K (m+1) q y)
    | succ n =>
      let z := concatBlock31 k K A B (m+1) C (n+1) p q y x
      have readZ : wordD31 k K (A:=A) (B:=C) (p+q) (wordIn k K ((n+1)+(m+1)) (p+q) z) =
          wordIn k K ((n+1)+(m+1)) ((p+q)+1) (internalN k K A ((n+1)+(m+1)) C (p+q) z) +
          wordIn k K ((n+1)+m) ((p+q)+1) (mergeN k K A ((n+1)+m) C (p+q) z) := by
        exact wordD31_wordIn_succ k K (A:=A) (B:=C) (p+q) ((n+1)+m) z
      rw [concatWord31_wordIn_wordIn k K (A:=A) (B:=B) (C:=C) p q (m+1) (n+1) y x]
      change wordD31 k K (A:=A) (B:=C) (p+q) (wordIn k K ((n+1)+(m+1)) (p+q) z) = _
      rw [readZ, wordD31_wordIn_succ k K (A:=B) (B:=C) q m y,
        wordD31_wordIn_succ k K (A:=A) (B:=B) p n x]
      simp only [map_add, LinearMap.add_apply]
      rw [concatWord31_wordIn_wordIn k K (A:=A) (B:=B) (C:=C) p (q+1) (m+1) (n+1)
        (internalN k K B (m+1) C q y) x]
      rw [concatWord31_wordIn_wordIn k K (A:=A) (B:=B) (C:=C) p (q+1) m (n+1) (mergeN k K B m C q y) x]
      rw [concatWord31_wordIn_wordIn k K (A:=A) (B:=B) (C:=C) (p+1) q (m+1) (n+1)
        y (internalN k K A (n+1) B p x)]
      rw [concatWord31_wordIn_wordIn k K (A:=A) (B:=B) (C:=C) (p+1) q (m+1) n y (mergeN k K A n B p x)]
      rw [wordLeibnizCast31_wordIn k K (A:=A) (C:=C)
        (rfl : (n+1)+(m+1)=(n+1)+(m+1)) (concatInternalLeftDegree31 p q)]
      rw [wordLeibnizCast31_wordIn k K (A:=A) (C:=C)
        (rfl : (n+1)+m=(n+1)+m) (concatInternalLeftDegree31 p q)]
      rw [wordLeibnizCast31_wordIn k K (A:=A) (C:=C)
        (rfl : (n+1)+(m+1)=(n+1)+(m+1)) (concatInternalRightDegree31 p q)]
      rw [wordLeibnizCast31_wordIn k K (A:=A) (C:=C) (concatMergeLength31 n m) (concatInternalRightDegree31 p q)]
      dsimp only [z]
      rw [concatInternalLeibniz31 k K (A:=A) (B:=B) (C:=C) (n+1) (m+1) p q y x,
        concatMergeLeibniz31 k K (A:=A) (B:=B) (C:=C) n m p q y x]
      simp only [map_add, map_smul, smul_add]
      ac_rfl

theorem concatWord31_leibniz (p q : ℤ)
    (y : (Word k K B C q : Type (u+1))) (x : (Word k K A B p : Type (u+1))) :
    wordD31 k K (A:=A) (B:=C) (p+q) (concatWord31 k K p q y x) =
      cast (congrArg (Word k K A C) (concatInternalLeftDegree31 p q))
        (concatWord31 k K p (q+1) (wordD31 k K (A:=B) (B:=C) q y) x) +
      degreeSign k q • cast (congrArg (Word k K A C) (concatInternalRightDegree31 p q))
        (concatWord31 k K (p+1) q y (wordD31 k K (A:=A) (B:=B) p x)) := by
  classical
  rw [← wordLeibnizCast31_cast k K (A:=A) (C:=C) (concatInternalLeftDegree31 p q),
    ← wordLeibnizCast31_cast k K (A:=A) (C:=C) (concatInternalRightDegree31 p q)]
  let D := wordD31 k K (A:=A) (B:=C) (p+q)
  let Dy := wordD31 k K (A:=B) (B:=C) q
  let Dx := wordD31 k K (A:=A) (B:=B) p
  let M := concatWord31 k K (A:=A) (B:=B) (C:=C) p q
  let ML := concatWord31 k K (A:=A) (B:=B) (C:=C) p (q+1)
  let MR := concatWord31 k K (A:=A) (B:=B) (C:=C) (p+1) q
  let TL := wordLeibnizCast31 k K (A:=A) (C:=C) (concatInternalLeftDegree31 p q)
  let TR := wordLeibnizCast31 k K (A:=A) (C:=C) (concatInternalRightDegree31 p q)
  have eqY : D.comp (M.flip x) = TL.comp ((ML.flip x).comp Dy) + degreeSign k q • TR.comp (MR.flip (Dx x)) := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun j : ℕ => (block k K B j C q : Type (u+1)))
    intro m
    apply LinearMap.ext
    intro y₀
    let Y := wordIn k K (A:=B) (B:=C) m q y₀
    have eqX : D.comp (M Y) = TL.comp (ML (Dy Y)) + degreeSign k q • TR.comp ((MR Y).comp Dx) := by
      apply DirectSum.linearMap_ext (R:=k)
        (M:=fun j : ℕ => (block k K A j B p : Type (u+1)))
      intro n
      apply LinearMap.ext
      intro x₀
      exact concatWordLeibniz31_wordIn k K p q n m y₀ x₀
    exact LinearMap.congr_fun eqX x
  exact LinearMap.congr_fun eqY y

#print axioms concatWord31_leibniz
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
