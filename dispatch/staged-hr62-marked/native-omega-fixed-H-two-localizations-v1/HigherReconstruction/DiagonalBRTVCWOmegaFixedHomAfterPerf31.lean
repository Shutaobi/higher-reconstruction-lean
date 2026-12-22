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
variable (T : BoundedCoh R) (q : ℤ) (hCW : CW73FirstDerivedHomInvariant31 k R)

theorem nativeSYFixedHomH_inverts_perfectCone31 :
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
    · simpa only [ha] using coneSY_pre_H_injective31 k (C:=T) hCW a.val a.property hK q
    · simpa only [ha] using coneSY_pre_H_surjective31 k (C:=T) hCW a.val a.property hK q
  let eL := LinearEquiv.ofBijective l hl
  let e : ModuleCat.of k (H (cochain k B T) (q+1)) ≅ ModuleCat.of k (H (cochain k A T) (q+1)) :=
    { hom := ModuleCat.ofHom l
      inv := ModuleCat.ofHom eL.symm.toLinearMap
      hom_inv_id := by
        ext x
        exact eL.symm_apply_apply x
      inv_hom_id := by
        ext x
        exact eL.apply_symm_apply x }
  change IsIso e.hom.op
  infer_instance

theorem nativeSYFixedHomH_inverts_quasi31 :
    (quasiIso R).IsInvertedBy (nativeSYFixedHomH31 k T (q+1)) := by
  intro A B f hf
  exact nativeSYFixedHomH_inverts_perfectCone31 k T q hCW f (quasiIso_le_perfectCone31 R f hf)

def nativeSYFixedHomH_afterAc31 : FirstDerived R ⥤ (ModuleCat.{u} k)ᵒᵖ :=
  qAcLift (nativeSYFixedHomH31 k T (q+1)) (nativeSYFixedHomH_inverts_quasi31 k T q hCW)

theorem nativeSYFixedHomH_afterAc_inverts31 :
    (perfectCone31 R).IsInvertedBy (qAc R ⋙ nativeSYFixedHomH_afterAc31 k T q hCW) := by
  have h : qAc R ⋙ nativeSYFixedHomH_afterAc31 k T q hCW = nativeSYFixedHomH31 k T (q+1) :=
    qAc_lift_fac (nativeSYFixedHomH31 k T (q+1)) (nativeSYFixedHomH_inverts_quasi31 k T q hCW)
  rw [h]
  exact nativeSYFixedHomH_inverts_perfectCone31 k T q hCW

def nativeSYFixedHomH_afterPerf31 : SecondDerived31 R ⥤ (ModuleCat.{u} k)ᵒᵖ :=
  qPerfLift31 (nativeSYFixedHomH_afterAc31 k T q hCW) (nativeSYFixedHomH_afterAc_inverts31 k T q hCW)

theorem nativeSYFixedHomH_afterPerf_map31 {A B : BoundedCoh R} (f : A ⟶ B) :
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
