import HigherReconstruction.DiagonalBRTVCWOmegaNativeFixedHomFunctor31
import HigherReconstruction.DiagonalBRTVCWOmegaConePreDetect31
import HigherReconstruction.DiagonalBRTVCWOmegaConePreSurject31
import HigherReconstruction.DiagonalBRTVNativePerfectConeQuasi31

/-! The literal fixed-target SY cohomology action inverts the actual
native perfect-cone generators. Consequently it has strict
factorizations through the same qAc and generated qPerf31. This is
an ordinary cohomology functor, not a full comparison of dg models. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPre

open CategoryTheory
open DiagonalTower (Chain)
open DiagonalClasses (H onH)
open BoundedCoh
open BoundedSingularHom (cochain CW73FirstDerivedHomInvariant31)
open OmegaNativeConeInverse31 (coneMarkedArrowChain31 coneSY_pre_H_injective31 coneSY_pre_H_surjective31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (T : BoundedCoh R) (q : ℤ)

theorem nativeSYFixedHomH_inverts_perfectCone31 (hCW : CW73FirstDerivedHomInvariant31 k R) :
    (perfectCone31 R).IsInvertedBy (nativeSYFixedHomH31 k T (q+1)) := by
  intro A B f hf
  let a := ofChain (A:=A) (B:=B) f
  have ha : coneMarkedArrowChain31 a.val a.property = (show Chain A.cochain B.cochain from f) := by
    cases f
    rfl
  have hK : nativePerfectK31 R (NativeCone31.cone a.val a.property) := hf
  let l := onH (preFullChain k (A:=A) (B:=B) (C:=T) f) (q+1)
  have hl : Function.Bijective l := by
    constructor
    · have h := coneSY_pre_H_injective31 k (C:=T) hCW a.val a.property hK q
      rw [ha] at h
      exact h
    · have h := coneSY_pre_H_surjective31 k (C:=T) hCW a.val a.property hK q
      rw [ha] at h
      exact h
  let eL := LinearEquiv.ofBijective l hl
  change IsIso (eL.toModuleIso.op).hom
  exact (eL.toModuleIso.op).isIso_hom

theorem nativeSYFixedHomH_inverts_quasi31 (hCW : CW73FirstDerivedHomInvariant31 k R) :
    (quasiIso R).IsInvertedBy (nativeSYFixedHomH31 k T (q+1)) := by
  intro A B f hf
  exact nativeSYFixedHomH_inverts_perfectCone31 k T q hCW f (quasiIso_le_perfectCone31 R f hf)

def nativeSYFixedHomH_afterAc31 (hCW : CW73FirstDerivedHomInvariant31 k R) : FirstDerived R ⥤ (ModuleCat.{u} k)ᵒᵖ :=
  qAcLift (nativeSYFixedHomH31 k T (q+1)) (nativeSYFixedHomH_inverts_quasi31 k T q hCW)

theorem nativeSYFixedHomH_afterAc_inverts31 (hCW : CW73FirstDerivedHomInvariant31 k R) :
    (perfectCone31 R).IsInvertedBy (qAc R ⋙ nativeSYFixedHomH_afterAc31 k T q hCW) := by
  have h : qAc R ⋙ nativeSYFixedHomH_afterAc31 k T q hCW = nativeSYFixedHomH31 k T (q+1) :=
    qAc_lift_fac (nativeSYFixedHomH31 k T (q+1)) (nativeSYFixedHomH_inverts_quasi31 k T q hCW)
  rw [h]
  exact nativeSYFixedHomH_inverts_perfectCone31 k T q hCW

def nativeSYFixedHomH_afterPerf31 (hCW : CW73FirstDerivedHomInvariant31 k R) : SecondDerived31 R ⥤ (ModuleCat.{u} k)ᵒᵖ :=
  qPerfLift31 (nativeSYFixedHomH_afterAc31 k T q hCW) (nativeSYFixedHomH_afterAc_inverts31 k T q hCW)

theorem nativeSYFixedHomH_afterPerf_map31 (hCW : CW73FirstDerivedHomInvariant31 k R) {A B : BoundedCoh R} (f : A ⟶ B) :
    (nativeSYFixedHomH_afterPerf31 k T q hCW).map ((qPerf31 R).map ((qAc R).map f)) =
      (nativeSYFixedHomH31 k T (q+1)).map f :=
  (qPerf_lift_map31 (nativeSYFixedHomH_afterAc31 k T q hCW)
    (nativeSYFixedHomH_afterAc_inverts31 k T q hCW) ((qAc R).map f)).trans
    (qAc_lift_map (nativeSYFixedHomH31 k T (q+1)) (nativeSYFixedHomH_inverts_quasi31 k T q hCW) f)

#print axioms nativeSYFixedHomH_inverts_perfectCone31
#print axioms nativeSYFixedHomH_inverts_quasi31
#print axioms nativeSYFixedHomH_afterPerf31
#print axioms nativeSYFixedHomH_afterPerf_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPre
end
