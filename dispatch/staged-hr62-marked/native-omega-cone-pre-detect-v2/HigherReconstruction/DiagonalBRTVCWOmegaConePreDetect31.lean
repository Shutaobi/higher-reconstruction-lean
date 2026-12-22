import HigherReconstruction.DiagonalBRTVCWOmegaConePreTwoSlots31
import HigherReconstruction.DiagonalBRTVCWNativePerfectFullVanishing31

/-! Actual ordinary precomposition by f detects boundaries in the
full SY colimit when its genuine native cone is perfect. The lifted
closed cochain is the raw −Q action on x minus the signed p action
on the given primitive. Its restriction along the literal i is −x. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31

open DiagonalTower (Chain)
open DiagonalClasses (H cls cycles cls_eq exacts onCycles onH onH_cls)
open DiagonalEnriched (boundary_at boundaries)
open BoundedCoh (Homogeneous delta shiftOneMap31 nativePerfectK31)
open BoundedCoh.NativeCone31 (cone)
open BoundedExterior (exteriorSign)
open BoundedSingularHom (cochain Limit differential CW73FirstDerivedHomInvariant31 nativePerfect_full_cycle_boundary31)
open BoundedSingularPre (preFullChain preLimit)
open OmegaSourceShift31 (preOrdinaryPlusOne31 preOrdinaryPlusOne_d31 prePlusOne_afterOrdinary31)
open OmegaRawPreFamily31 (rawPreFull31 rawPreFull_defect31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem coneSY_pre_detect_boundary31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (f : Homogeneous A B 0) (hf : delta 0 f = 0) (hK : nativePerfectK31 R (cone f hf))
    (q : ℤ) (x : Limit k B C (q+1)) (hx : differential k B C (q+1) x = 0)
    (y : Limit k A C q)
    (hy : differential k A C q y =
      preLimit k (A:=A) (B:=B) (C:=C) (coneMarkedArrowChain31 f hf) (q+1) x) :
    ∃ w : Limit k B C q, differential k B C q w = x := by
  let K := cone f hf
  let f0 := coneMarkedArrowChain31 f hf
  let Q := negativeConeTargetOut31 f hf
  let p := coneSourceOutChain31 f hf
  let ι := coneTargetInChain31 f hf
  let σ := exteriorSign k (q+1)
  let a : Limit k K C (q+1) := rawPreFull31 k (A:=K) (B:=B) (C:=C) Q (q+1) x
  let b : Limit k K C (q+1) := preOrdinaryPlusOne31 k (A:=K) (B:=A) (C:=C) p q y
  let z := a - σ • b
  have ha : differential k K C (q+1) a =
      σ • preOrdinaryPlusOne31 k (A:=K) (B:=B) (C:=C) (Chain.comp (shiftOneMap31 f0) p) (q+1) x := by
    have h := rawPreFull_defect31 k (A:=K) (B:=B) (C:=C) Q (Chain.comp (shiftOneMap31 f0) p)
      (negativeConeTargetOut_defect31 f hf) (q+1) x
    rw [hx,map_zero,sub_zero] at h
    exact h
  have hb : differential k K C (q+1) b =
      preOrdinaryPlusOne31 k (A:=K) (B:=B) (C:=C) (Chain.comp (shiftOneMap31 f0) p) (q+1) x := by
    change differential k K C (q+1) (preOrdinaryPlusOne31 k (A:=K) (B:=A) (C:=C) p q y) = _
    rw [preOrdinaryPlusOne_d31,hy]
    exact prePlusOne_afterOrdinary31 k f0 p (q+1) x
  have hz : differential k K C (q+1) z = 0 := by
    change differential k K C (q+1) (a - σ • b) = 0
    rw [map_sub,map_smul,ha,hb,sub_self]
  have hi : preLimit k (A:=B) (B:=K) (C:=C) ι (q+1) z = -x := by
    change preLimit k (A:=B) (B:=K) (C:=C) ι (q+1) (a - σ • b) = -x
    have h₁ : preLimit k (A:=B) (B:=K) (C:=C) ι (q+1) a = -x :=
      cone_i_negQ31 k f hf (q+1) x
    have h₂ : preLimit k (A:=B) (B:=K) (C:=C) ι (q+1) b = 0 :=
      cone_i_prePlus_p_zero31 k f hf q y
    rw [map_sub,map_smul,h₁,h₂,smul_zero,sub_zero]
  obtain ⟨w,hw⟩ := nativePerfect_full_cycle_boundary31 k R K C hCW hK q z hz
  let P := preFullChain k (A:=B) (B:=K) (C:=C) ι
  have hd : differential k B C q (P.app q w) = P.app (q+1) (differential k K C q w) := P.comm q w
  refine ⟨-(P.app q w),?_⟩
  rw [map_neg,hd,hw]
  change -(preLimit k (A:=B) (B:=K) (C:=C) ι (q+1) z) = x
  rw [hi,neg_neg]

theorem coneSY_pre_H_injective31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (f : Homogeneous A B 0) (hf : delta 0 f = 0) (hK : nativePerfectK31 R (cone f hf)) (q : ℤ) :
    Function.Injective (onH (preFullChain k (A:=A) (B:=B) (C:=C) (coneMarkedArrowChain31 f hf)) (q+1)) := by
  let P := preFullChain k (A:=A) (B:=B) (C:=C) (coneMarkedArrowChain31 f hf)
  have hz : ∀ e : H (cochain k B C) (q+1), onH P (q+1) e = 0 → e = 0 := by
    intro e he
    obtain ⟨x,rfl⟩ := (exacts (cochain k B C) (q+1)).mkQ_surjective e
    rw [onH_cls] at he
    have hb := (cls_eq (onCycles P (q+1) x) 0).1 (he.trans (map_zero _).symm)
    let a : Limit k A C (q+1) := preLimit k (A:=A) (B:=B) (C:=C) (coneMarkedArrowChain31 f hf) (q+1) x.val
    change a - 0 ∈ boundaries (cochain k A C) (q+1) at hb
    rw [sub_zero] at hb
    obtain ⟨y,hy⟩ := (boundary_at (D:=cochain k A C) (n:=q) a).1 hb
    obtain ⟨w,hw⟩ := coneSY_pre_detect_boundary31 k hCW f hf hK q x.val x.property y hy
    have hx : x.val ∈ boundaries (cochain k B C) (q+1) :=
      (boundary_at (D:=cochain k B C) (n:=q) x.val).2 ⟨w,hw⟩
    have ht : cls (cochain k B C) (q+1) x = cls (cochain k B C) (q+1) 0 := by
      apply (cls_eq x 0).2
      change x.val - (0 : (cochain k B C).X (q+1)) ∈ boundaries (cochain k B C) (q+1)
      rwa [sub_zero]
    exact ht.trans (map_zero _)
  intro x y h
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub,h,sub_self]

#print axioms coneSY_pre_detect_boundary31
#print axioms coneSY_pre_H_injective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31
end
