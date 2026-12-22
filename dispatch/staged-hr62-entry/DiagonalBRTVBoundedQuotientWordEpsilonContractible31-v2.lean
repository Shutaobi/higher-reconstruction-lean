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

private theorem epsilonContractIn31 : (-1:ℤ)+1 = 0 := by decide

private theorem epsilonContractCast31 {p q : ℤ} (e : p = q) (w : Word k K A B p) :
    concatWordTransport31 k K e w = cast (congrArg (Word k K A B) e) w := by
  cases e
  rfl

private theorem epsilonContractDTransport31 {p q : ℤ} (e : p = q) (w : Word k K A B p) :
    wordD31 k K (A:=A) (B:=B) q (concatWordTransport31 k K e w) =
      concatWordTransport31 k K (congrArg (fun d : ℤ => d+1) e) (wordD31 k K p w) := by
  cases e
  rfl

private theorem epsilonContractTrans31 {p q r : ℤ} (e : p = q) (f : q = r) (w : Word k K A B p) :
    concatWordTransport31 k K f (concatWordTransport31 k K e w) =
      concatWordTransport31 k K (e.trans f) w := by
  cases e
  cases f
  rfl

theorem epsilonWord31_boundaryRaw (X : BoundedCoh R) (hX : K X) :
    wordBoundaryRaw0_31 k K X X (epsilonWord31 k K X hX) = zeroWord k K (idHom X) := by
  change wordD31 k K (A:=X) (B:=X) (-1) (epsilonWord31 k K X hX) = _
  exact epsilonWord31_d_identity k K X hX

def epsilonLeftPrimitive31 (X : BoundedCoh R) (hX : K X) (x : Word k K A X 0) :
    Word k K A X (-1) :=
  concatWordTransport31 k K (A:=A) (B:=X) (Int.zero_add (-1))
    (concatWord31 k K (A:=A) (B:=X) (C:=X) 0 (-1) (epsilonWord31 k K X hX) x)

def epsilonRightPrimitive31 (X : BoundedCoh R) (hX : K X) (y : Word k K X B 0) :
    Word k K X B (-1) :=
  concatWordTransport31 k K (A:=X) (B:=B) (Int.add_zero (-1))
    (concatWord31 k K (A:=X) (B:=X) (C:=B) (-1) 0 y (epsilonWord31 k K X hX))

theorem epsilonLeftPrimitive31_d (X : BoundedCoh R) (hX : K X) (x : Word k K A X 0)
    (hx : wordD31 k K (A:=A) (B:=X) 0 x = 0) :
    wordBoundaryRaw0_31 k K A X (epsilonLeftPrimitive31 k K X hX x) = x := by
  change concatWordTransport31 k K (A:=A) (B:=X) epsilonContractIn31
    (wordD31 k K (A:=A) (B:=X) (-1) (concatWordTransport31 k K (Int.zero_add (-1))
      (concatWord31 k K (A:=A) (B:=X) (C:=X) 0 (-1) (epsilonWord31 k K X hX) x))) = x
  rw [epsilonContractDTransport31 k K, concatWord31_leibniz k K (A:=A) (B:=X) (C:=X) 0 (-1),
    epsilonWord31_d_identity k K X hX, hx]
  rw [← epsilonContractCast31 k K (A:=A) (B:=X) (concatInternalLeftDegree31 0 (-1)),
    ← epsilonContractCast31 k K (A:=A) (B:=X) (concatInternalRightDegree31 0 (-1))]
  simp only [map_zero, smul_zero, add_zero, epsilonContractTrans31]
  exact concatWord31_id_left k K (A:=A) (B:=X) 0 x

theorem epsilonRightPrimitive31_d (X : BoundedCoh R) (hX : K X) (y : Word k K X B 0)
    (hy : wordD31 k K (A:=X) (B:=B) 0 y = 0) :
    wordBoundaryRaw0_31 k K X B (epsilonRightPrimitive31 k K X hX y) = y := by
  change concatWordTransport31 k K (A:=X) (B:=B) epsilonContractIn31
    (wordD31 k K (A:=X) (B:=B) (-1) (concatWordTransport31 k K (Int.add_zero (-1))
      (concatWord31 k K (A:=X) (B:=X) (C:=B) (-1) 0 y (epsilonWord31 k K X hX)))) = y
  rw [epsilonContractDTransport31 k K, concatWord31_leibniz k K (A:=X) (B:=X) (C:=B) (-1) 0,
    hy, epsilonWord31_d_identity k K X hX]
  rw [← epsilonContractCast31 k K (A:=X) (B:=B) (concatInternalLeftDegree31 (-1) 0),
    ← epsilonContractCast31 k K (A:=X) (B:=B) (concatInternalRightDegree31 (-1) 0)]
  have hs : degreeSign k (0:ℤ) = 1 := by simp [degreeSign]
  simp only [map_zero, LinearMap.zero_apply, zero_add, hs, one_smul, epsilonContractTrans31]
  exact concatWord31_id_right k K (A:=X) (B:=B) 0 y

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
