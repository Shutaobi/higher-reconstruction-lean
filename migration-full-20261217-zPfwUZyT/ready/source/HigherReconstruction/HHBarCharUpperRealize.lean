import HigherReconstruction.HHBarCharUpperRetract

noncomputable section
namespace HigherReconstruction
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalRect DiagonalEnriched
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
  {U V W Z : Probe A p} {i j n q t l : ℤ}
set_option maxHeartbeats 480000

namespace Characteristic.Upper

open Characteristic.Corner
namespace Retract
variable {k : Type v} [Field k] {φ : k →+* A}
    {D : DiagonalDGA.Algebra.{v,u} k}
    (S : Retract U V) (I : Iso D (Endk φ V)) (P : Idem D)
    (e : I.eq 0 P.e = S.proj)

include e in
theorem spread_mem (x : (Endk φ U).c.X n) :
    (I.eq n).symm (S.over φ n x) ∈ P.part n := by
  constructor
  · apply (I.eq n).injective
    rw [Idem.left,I.mul,e,LinearEquiv.apply_symm_apply]
    exact S.stable_left _
  · apply (I.eq n).injective
    rw [Idem.right,LinearMap.flip_apply,I.mul,e,LinearEquiv.apply_symm_apply]
    exact S.stable_right _

def compress (n : ℤ) : (Endk φ U).c.X n →ₗ[k] P.algebra.c.X n :=
  ((I.eq n).symm.toLinearMap.comp (S.over φ n)).codRestrict _ (fun x => S.spread_mem I P e x)

theorem compress_eval (x : (Endk φ U).c.X n) :
    I.eq n (S.compress I P e n x).val = S.spread.app n x :=
  (I.eq n).apply_symm_apply _

theorem bijective (n : ℤ) : Function.Bijective (S.compress I P e n) := by
  constructor
  · intro x y a
    apply S.faithful φ n
    exact (S.compress_eval I P e _).symm.trans
      ((congrArg (fun z : P.algebra.c.X n => I.eq n z.val) a).trans (S.compress_eval I P e _))
  · intro z
    refine ⟨S.trim.app n (I.eq n z.val),?_⟩
    apply Subtype.ext
    apply (I.eq n).injective
    have h : I.eq n (D.m (zero_add n) P.e (D.m (add_zero n) z.val P.e)) = I.eq n z.val := by
      rw [show D.m (add_zero n) z.val P.e=z.val from z.property.2,
          show D.m (zero_add n) P.e z.val=z.val from z.property.1]
    rw [I.mul,I.mul,e] at h
    rw [compress_eval,spread_trim]
    exact h

def realize : Iso (Endk φ U) P.algebra where
  eq n := LinearEquiv.ofBijective _ (S.bijective I P e n)
  d n x := by
    apply Subtype.ext
    apply (I.eq _).injective
    change I.eq _ (D.c.d _ (S.compress I P e n x).val) =
      I.eq _ (S.compress I P e (n+1) _).val
    rw [← I.d,S.compress_eval,S.compress_eval]
    exact S.spread.comm _ _
  one := by
    apply Subtype.ext
    apply (I.eq _).injective
    change I.eq _ (S.compress I P e 0 _).val = I.eq _ P.e
    rw [S.compress_eval,e];rfl
  mul {i j n} a x y := by
    apply Subtype.ext
    apply (I.eq _).injective
    change I.eq _ (S.compress I P e n _).val =
      I.eq _ (D.m a (S.compress I P e i x).val (S.compress I P e j y).val)
    rw [I.mul,S.compress_eval,S.compress_eval,S.compress_eval]
    exact S.spread_mul a x y

#print axioms realize
end Retract


end Characteristic.Upper
end HigherReconstruction
