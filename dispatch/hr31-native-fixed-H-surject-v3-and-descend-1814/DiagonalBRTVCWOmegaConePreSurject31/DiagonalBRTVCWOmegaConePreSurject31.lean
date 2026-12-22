import HigherReconstruction.DiagonalBRTVCWOmegaConeOriginalJAction31
import HigherReconstruction.DiagonalBRTVCWOmegaConePreTwoSlots31
import HigherReconstruction.DiagonalBRTVCWNativePerfectFullVanishing31

/-! The ordinary right action of f on the original full SY H is
surjective when the genuine native cone is perfect. The argument
uses the explicit signed p and J actions and an actual primitive,
not a presumed equivalence of the complete marked models. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31

open DiagonalTower (Chain)
open DiagonalClasses (H cls cycles cls_eq exacts onH onH_cls)
open DiagonalEnriched (boundary_at)
open BoundedCoh (Homogeneous delta nativePerfectK31)
open BoundedCoh.NativeCone31 (cone)
open BoundedExterior (exteriorSign)
open BoundedSingularHom (cochain Limit differential CW73FirstDerivedHomInvariant31 nativePerfect_full_cycle_boundary31)
open BoundedSingularPre (preLimit preFullChain)
open OmegaSourceShift31 (preOrdinaryPlusOne31 preOrdinaryPlusOne_d31)
open OmegaTargetShift31 (ordinaryPre_comp31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem coneSY_pre_lift_cycle_mod_boundary31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (f : Homogeneous A B 0) (hf : delta 0 f = 0) (hK : nativePerfectK31 R (cone f hf))
    (q : ℤ) (x : Limit k A C (q+1)) (hx : differential k A C (q+1) x = 0) :
    ∃ y : Limit k B C (q+1), differential k B C (q+1) y = 0 ∧
      ∃ z : Limit k A C q, differential k A C q z =
        preLimit k (A:=A) (B:=B) (C:=C) (coneMarkedArrowChain31 f hf) (q+1) y - x := by
  let K := cone f hf
  let f0 := coneMarkedArrowChain31 f hf
  let p := coneSourceOutChain31 f hf
  let ι := coneTargetInChain31 f hf
  let I := Chain.comp ι f0
  let σ := exteriorSign k (q+1)
  let xp : Limit k K C ((q+1)+1) := preOrdinaryPlusOne31 k (A:=K) (B:=A) (C:=C) p (q+1) x
  have hxp : differential k K C ((q+1)+1) xp = 0 := by
    change differential k K C ((q+1)+1)
      (preOrdinaryPlusOne31 k (A:=K) (B:=A) (C:=C) p (q+1) x) = 0
    rw [preOrdinaryPlusOne_d31,hx,map_zero]
  obtain ⟨w,hw⟩ := nativePerfect_full_cycle_boundary31 k R K C hCW hK (q+1) xp hxp
  let j0 : Limit k A C q := rawPreOriginalConeJ31 k (C:=C) f hf q w
  let P := preFullChain k (A:=B) (B:=K) (C:=C) ι
  let y0 : Limit k B C (q+1) := P.app (q+1) w
  have hy0 : differential k B C (q+1) y0 = 0 := by
    calc
      _ = P.app ((q+1)+1) (differential k K C (q+1) w) := P.comm (q+1) w
      _ = _ := by
        rw [hw]
        exact cone_i_prePlus_p_zero31 k f hf (q+1) x
  have hJ : differential k A C q j0 - x =
      σ • preLimit k (A:=A) (B:=B) (C:=C) f0 (q+1) y0 := by
    have hi := rawPreOriginalConeJ_defect31 k (C:=C) f hf q w
    rw [hw] at hi
    change differential k A C q j0 -
        rawPreOriginalConeJ31 k (C:=C) f hf (q+1)
          (preOrdinaryPlusOne31 k (A:=K) (B:=A) (C:=C) p (q+1) x) =
      σ • preLimit k (A:=A) (B:=K) (C:=C) I (q+1) w at hi
    rw [cone_pre_p_then_original_J31, ← ordinaryPre_comp31] at hi
    exact hi
  refine ⟨(-σ) • y0, ?_, -j0, ?_⟩
  · rw [map_smul,hy0,smul_zero]
  · calc
      differential k A C q (-j0) = -(differential k A C q j0) := map_neg _ _
      _ = -(differential k A C q j0 - x) - x := by rw [neg_sub]; abel
      _ = -(σ • preLimit k (A:=A) (B:=B) (C:=C) f0 (q+1) y0) - x := by rw [hJ]
      _ = _ := by rw [map_smul,neg_smul]

theorem coneSY_pre_H_surjective31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (f : Homogeneous A B 0) (hf : delta 0 f = 0) (hK : nativePerfectK31 R (cone f hf)) (q : ℤ) :
    Function.Surjective (onH (preFullChain k (A:=A) (B:=B) (C:=C) (coneMarkedArrowChain31 f hf)) (q+1)) := by
  intro c
  obtain ⟨x,rfl⟩ := (exacts (cochain k A C) (q+1)).mkQ_surjective c
  obtain ⟨y,hy,z,hz⟩ := coneSY_pre_lift_cycle_mod_boundary31 k hCW f hf hK q x.val x.property
  let a : cycles (cochain k B C) (q+1) := ⟨y,hy⟩
  refine ⟨cls (cochain k B C) (q+1) a, ?_⟩
  rw [onH_cls]
  apply (cls_eq _ _).2
  let x₀ : Limit k A C (q+1) := x.val
  let p₀ : Limit k A C (q+1) := preLimit k (A:=A) (B:=B) (C:=C) (coneMarkedArrowChain31 f hf) (q+1) y
  let b : Limit k A C (q+1) := p₀ - x₀
  change b ∈ DiagonalEnriched.boundaries (cochain k A C) (q+1)
  have hzb : ((cochain k A C).d q) z = b := hz
  exact (boundary_at (D:=cochain k A C) (n:=q) b).2 ⟨z,hzb⟩

#print axioms coneSY_pre_lift_cycle_mod_boundary31
#print axioms coneSY_pre_H_surjective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31
end
