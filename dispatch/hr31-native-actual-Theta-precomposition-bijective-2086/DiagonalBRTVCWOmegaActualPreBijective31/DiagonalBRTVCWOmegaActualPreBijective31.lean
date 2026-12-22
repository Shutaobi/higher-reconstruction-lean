import HigherReconstruction.DiagonalBRTVCWOmegaFixedHomAfterPerf31

/-! Export the literal vector-space bijection already used to prove
that the fixed-target functor inverts native perfect-cone arrows.
The only external input is the same explicit CW73 assumption. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory
open DiagonalTower (Chain)
open DiagonalClasses (onH)
open BoundedCoh
open BoundedSingularHom (CW73FirstDerivedHomInvariant31)
open BoundedSingularPre (preFullChain)
open OmegaNativeConeInverse31 (coneMarkedArrowChain31 coneSY_pre_H_injective31 coneSY_pre_H_surjective31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

theorem nativeSYActualPre_bijective31 (hCW : CW73FirstDerivedHomInvariant31 k R) (T : BoundedCoh R)
    {A B : BoundedCoh R} (f : A ⟶ B) (hf : perfectCone31 R f) :
    Function.Bijective (onH (preFullChain k (A:=A) (B:=B) (C:=T)
      (show Chain A.cochain B.cochain from f)) 0) := by
  let a := ofChain (A:=A) (B:=B) f
  have ha : coneMarkedArrowChain31 a.val a.property = (show Chain A.cochain B.cochain from f) := by
    cases f
    rfl
  have hK : nativePerfectK31 R (NativeCone31.cone a.val a.property) := hf
  constructor
  · have h := coneSY_pre_H_injective31 k (C:=T) hCW a.val a.property hK (-1)
    rw [ha] at h
    exact h
  · have h := coneSY_pre_H_surjective31 k (C:=T) hCW a.val a.property hK (-1)
    rw [ha] at h
    exact h

#print axioms nativeSYActualPre_bijective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
