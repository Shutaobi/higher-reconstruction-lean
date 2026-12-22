import HigherReconstruction.DiagonalBRTVBoundedQuotientWordEpsilon31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatWordUnit31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatHZero31

/-! A K-object is killed on both sides in degree-zero cohomology. The
primitives are its actual one-contraction word composed with the cycle. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

theorem epsilonWord31_boundaryRaw (X : BoundedCoh R) (hX : K X) :
    wordBoundaryRaw0_31 k K X X (epsilonWord31 k K X hX) = zeroWord k K (idHom X) := by
  change wordD31 k K (A:=X) (B:=X) (-1) (epsilonWord31 k K X hX) = _
  exact epsilonWord31_d_identity k K X hX

def epsilonLeftPrimitive31 (X : BoundedCoh R) (hX : K X) (x : Word k K A X 0) :
    Word k K A X (-1) :=
  cast (congrArg (Word k K A X) (Int.zero_add (-1)))
    (concatWord31 k K (A:=A) (B:=X) (C:=X) 0 (-1) (epsilonWord31 k K X hX) x)

def epsilonRightPrimitive31 (X : BoundedCoh R) (hX : K X) (y : Word k K X B 0) :
    Word k K X B (-1) :=
  cast (congrArg (Word k K X B) (Int.add_zero (-1)))
    (concatWord31 k K (A:=X) (B:=X) (C:=B) (-1) 0 y (epsilonWord31 k K X hX))

theorem epsilonLeftPrimitive31_d (X : BoundedCoh R) (hX : K X) (x : Word k K A X 0)
    (hx : wordD31 k K (A:=A) (B:=X) 0 x = 0) :
    wordBoundaryRaw0_31 k K A X (epsilonLeftPrimitive31 k K X hX x) = x := by
  have e := concatWord31_leibniz k K (A:=A) (B:=X) (C:=X) 0 (-1) (epsilonWord31 k K X hX) x
  rw [epsilonWord31_d_identity k K X hX, hx] at e
  have hz : concatWord31 k K (A:=A) (B:=X) (C:=X) ((0:ℤ)+1) (-1)
      (epsilonWord31 k K X hX) (0 : Word k K A X ((0:ℤ)+1)) = 0 :=
    map_zero (concatWord31 k K (A:=A) (B:=X) (C:=X) ((0:ℤ)+1) (-1) (epsilonWord31 k K X hX))
  rw [hz] at e
  change wordBoundaryRaw0_31 k K A X (epsilonLeftPrimitive31 k K X hX x) =
    concatWord31 k K (A:=A) (B:=X) (C:=X) 0 0 (zeroWord k K (idHom X)) x +
      degreeSign k (-1) • (0 : Word k K A X 0) at e
  rw [smul_zero, add_zero] at e
  exact e.trans (concatWord31_id_left k K (A:=A) (B:=X) 0 x)

theorem epsilonRightPrimitive31_d (X : BoundedCoh R) (hX : K X) (y : Word k K X B 0)
    (hy : wordD31 k K (A:=X) (B:=B) 0 y = 0) :
    wordBoundaryRaw0_31 k K X B (epsilonRightPrimitive31 k K X hX y) = y := by
  have e := concatWord31_leibniz k K (A:=X) (B:=X) (C:=B) (-1) 0 y (epsilonWord31 k K X hX)
  rw [hy, epsilonWord31_d_identity k K X hX] at e
  have hz : concatWord31 k K (A:=X) (B:=X) (C:=B) (-1) ((0:ℤ)+1)
      (0 : Word k K X B ((0:ℤ)+1)) (epsilonWord31 k K X hX) = 0 := by
    rw [map_zero, LinearMap.zero_apply]
  rw [hz] at e
  change wordBoundaryRaw0_31 k K X B (epsilonRightPrimitive31 k K X hX y) =
    (0 : Word k K X B 0) + degreeSign k (0:ℤ) •
      concatWord31 k K (A:=X) (B:=X) (C:=B) 0 0 y (zeroWord k K (idHom X)) at e
  have hs : degreeSign k (0:ℤ) = 1 := by simp [degreeSign]
  rw [zero_add, hs, one_smul] at e
  exact e.trans (concatWord31_id_right k K (A:=X) (B:=B) 0 y)

theorem wordHZeroToK31 (X : BoundedCoh R) (hX : K X) (x : WordHZero31 k K A X) : x = 0 := by
  obtain ⟨v,rfl⟩ := (wordBoundaries0_31 k K A X).mkQ_surjective x
  apply (Submodule.Quotient.mk_eq_zero (wordBoundaries0_31 k K A X)).mpr
  refine ⟨epsilonLeftPrimitive31 k K X hX v.val, Subtype.ext ?_⟩
  exact epsilonLeftPrimitive31_d k K X hX v.val (LinearMap.mem_ker.mp v.property)

theorem wordHZeroFromK31 (X : BoundedCoh R) (hX : K X) (y : WordHZero31 k K X B) : y = 0 := by
  obtain ⟨v,rfl⟩ := (wordBoundaries0_31 k K X B).mkQ_surjective y
  apply (Submodule.Quotient.mk_eq_zero (wordBoundaries0_31 k K X B)).mpr
  refine ⟨epsilonRightPrimitive31 k K X hX v.val, Subtype.ext ?_⟩
  exact epsilonRightPrimitive31_d k K X hX v.val (LinearMap.mem_ker.mp v.property)

theorem wordHZeroIdentityClassK31 (X : BoundedCoh R) (hX : K X) :
    wordHZeroClass31 k K X X (wordZeroCycle31 k K (idHom X) (idHom_closed X)) = 0 :=
  wordHZeroFromK31 k K X hX _

#print axioms epsilonWord31_boundaryRaw
#print axioms epsilonLeftPrimitive31_d
#print axioms epsilonRightPrimitive31_d
#print axioms wordHZeroToK31
#print axioms wordHZeroFromK31
#print axioms wordHZeroIdentityClassK31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
