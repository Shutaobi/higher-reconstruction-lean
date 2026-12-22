import HigherReconstruction.DiagonalBRTVCWNativeConeStrictSquare31
import HigherReconstruction.DiagonalBRTVCWOmegaOrdinaryPostPlusOneAfter31
import HigherReconstruction.DiagonalBRTVCWOmegaOrdinaryPlusOnePostComp31
import HigherReconstruction.DiagonalBRTVCWOmegaOrdinaryInterchange31

/-! The two exact same-arrow slot calculations for the original
cone-square map in full SY. Ordinary composition and the signed
degree+1 map p are computed on the original colimit, not substituted
by an abstract Hom functor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31

open DiagonalTower (Chain)
open BoundedCoh (Homogeneous delta shiftOne31 shiftOneMap31)
open BoundedCoh.NativeCone31 (cone)
open BoundedSingularHom (Limit)
open BoundedSingularPostStage (postLimit31 pre_post_limit31)
open BoundedSingularPre (preLimit)
open OmegaTargetShift31 (postOrdinaryPlusOne31 postPlusOne_after31 postPlusOne_comp31
  ordinaryPre_comp31 postPlusOne_pre31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B A' B' : BoundedCoh R}
variable (f : Homogeneous A B 0) (hf : delta 0 f = 0)
variable (g : Homogeneous A' B' 0) (hg : delta 0 g = 0)
variable (u : Chain A.cochain A'.cochain) (v : Chain B.cochain B'.cochain)
variable (h : Chain.comp v (coneMarkedArrowChain31 f hf) = Chain.comp (coneMarkedArrowChain31 g hg) u)
local notation "K" => cone f hf
local notation "K'" => cone g hg
local notation "ι" => coneTargetInChain31 f hf
local notation "ι'" => coneTargetInChain31 g hg
local notation "p" => coneSourceOutChain31 f hf
local notation "p'" => coneSourceOutChain31 g hg
local notation "α" => strictNativeConeSquare31 f hf g hg u v h

theorem coneSquare_left_read31 (ε : Limit k K K (-1)) :
    postOrdinaryPlusOne31 k (A:=B) (B:=K') (C:=A') p' (-1)
        (preLimit k (A:=B) (B:=K) (C:=K') ι (-1)
          (postLimit31 k (A:=K) (B:=K) (C:=K') α (-1) ε)) =
      postLimit31 k (A:=B) (B:=A) (C:=A') u 0 (coneSY_pεi31 k f hf ε) := by
  let P := postOrdinaryPlusOne31 k (A:=B) (B:=K') (C:=A') p' (-1)
  let η := preLimit k (A:=B) (B:=K) (C:=K) ι (-1) ε
  calc
    _ = P (postLimit31 k (A:=B) (B:=K) (C:=K') α (-1) η) :=
      congrArg P (LinearMap.congr_fun (pre_post_limit31 k (A:=B) (B:=K) (C:=K) (D:=K') ι α (-1)) ε)
    _ = postOrdinaryPlusOne31 k (A:=B) (B:=K) (C:=A') (Chain.comp p' α) (-1) η :=
      postPlusOne_after31 k (A:=B) α p' (-1) η
    _ = postOrdinaryPlusOne31 k (A:=B) (B:=K) (C:=A') (Chain.comp (shiftOneMap31 u) p) (-1) η := by
      rw [strictNativeConeSquare_p31 f hf g hg u v h]
    _ = _ := (postPlusOne_comp31 k (A:=B) p u (-1) η).symm

theorem coneSquare_right_read31 (δ : Limit k K' K' (-1)) :
    postOrdinaryPlusOne31 k (A:=B) (B:=K') (C:=A') p' (-1)
        (preLimit k (A:=B) (B:=K) (C:=K') ι (-1)
          (preLimit k (A:=K) (B:=K') (C:=K') α (-1) δ)) =
      preLimit k (A:=B) (B:=B') (C:=A') v 0 (coneSY_pεi31 k g hg δ) := by
  let P := postOrdinaryPlusOne31 k (A:=B) (B:=K') (C:=A') p' (-1)
  let η := preLimit k (A:=B') (B:=K') (C:=K') ι' (-1) δ
  calc
    _ = P (preLimit k (A:=B) (B:=K') (C:=K') (Chain.comp α ι) (-1) δ) :=
      congrArg P (ordinaryPre_comp31 k (D:=K') ι α (-1) δ)
    _ = P (preLimit k (A:=B) (B:=K') (C:=K') (Chain.comp ι' v) (-1) δ) := by
      rw [strictNativeConeSquare_i31 f hf g hg u v h]
    _ = P (preLimit k (A:=B) (B:=B') (C:=K') v (-1) η) :=
      congrArg P (ordinaryPre_comp31 k (D:=K') v ι' (-1) δ).symm
    _ = _ := postPlusOne_pre31 k v p' (-1) η

#print axioms coneSquare_left_read31
#print axioms coneSquare_right_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31
end
