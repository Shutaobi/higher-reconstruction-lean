import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEval31
import HigherReconstruction.DiagonalBRTVBoundedQuotientWordD31

/-! The exact length-zero chain-square for a given target generator map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
open PointRecovery.Morita (Table)

universe u v w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {O : Type w}
variable {T : Table.{u,v,w} k O} {obj : BoundedCoh R → O}
variable (G : WordTargetGen31 k K T obj)

/-- Chain compatibility on the original homogeneous Hom, before adjoining
any contractions. This is checked in the intended target, not inferred
from its degree-zero cohomology. -/
def WordTargetZeroComm31 : Prop :=
  ∀ (A B : BoundedCoh R) (q : ℤ) (f : Homogeneous A B q),
    (T.hom (obj A) (obj B)).d q (G.onZero A B q (ULift.up f)) =
      G.onZero A B (q+1) (ULift.up (delta q f))

theorem nativeWordD_zeroWord31 {A B : BoundedCoh R} (q : ℤ) (f : Homogeneous A B q) :
    wordD31 k K q (zeroWord k K f) = zeroWord k K (delta q f) :=
  wordD31_wordIn_zero k K q (ULift.up f)

theorem wordTargetEval31_d_zeroWord (hZero : WordTargetZeroComm31 k K G)
    (A B : BoundedCoh R) (q : ℤ) (f : Homogeneous A B q) :
    (T.hom (obj A) (obj B)).d q (wordTargetEval31 k K G A B q (zeroWord k K f)) =
      wordTargetEval31 k K G A B (q+1) (wordD31 k K q (zeroWord k K f)) := by
  rw [nativeWordD_zeroWord31 k K q f, wordTargetEval31_zeroWord k K G A B q f,
    wordTargetEval31_zeroWord k K G A B (q+1) (delta q f)]
  exact hZero A B q f

theorem wordTargetEval31_d_wordIn_zero (hZero : WordTargetZeroComm31 k K G)
    (A B : BoundedCoh R) (q : ℤ) (x : (block k K A 0 B q : Type (u+1))) :
    (T.hom (obj A) (obj B)).d q (wordTargetEval31 k K G A B q (wordIn k K 0 q x)) =
      wordTargetEval31 k K G A B (q+1) (wordD31 k K q (wordIn k K 0 q x)) := by
  cases x with
  | up f => exact wordTargetEval31_d_zeroWord k K G hZero A B q f

#print axioms nativeWordD_zeroWord31
#print axioms wordTargetEval31_d_zeroWord
#print axioms wordTargetEval31_d_wordIn_zero
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
