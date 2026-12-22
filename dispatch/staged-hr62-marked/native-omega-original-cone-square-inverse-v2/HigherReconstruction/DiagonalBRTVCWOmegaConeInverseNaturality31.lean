import HigherReconstruction.DiagonalBRTVCWNativeRelativeEpsilon31
import HigherReconstruction.DiagonalBRTVCWOmegaConeSquareRead31
import HigherReconstruction.DiagonalBRTVCWOmegaNativeConeRightHZero31

/-! The true inverse representative commutes in H⁰ with an original
strict commutative cone square. The homotopy is obtained internally
from the actual native-perfect source and the relative difference
of the two displayed contractions. It is not an external equivalence
or an arbitrary image of the marked arrow. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31

open DiagonalTower (Chain)
open DiagonalClasses (cls cls_eq onH onH_cls)
open DiagonalEnriched (boundary_at boundaries)
open BoundedCoh (Homogeneous delta nativePerfectK31)
open BoundedCoh.NativeCone31 (cone)
open BoundedSingularHom (cochain Limit differential thetaCycle CW73FirstDerivedHomInvariant31
  actual_native_epsilon_relative_boundary31)
open BoundedSingularPre (preLimit preFullChain)
open BoundedSingularPostStage (postLimit31 postFullChain31)
open OmegaTargetShift31 (postOrdinaryPlusOne31 postOrdinaryPlusOne_d31)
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
local notation "p'" => coneSourceOutChain31 g hg
local notation "α" => strictNativeConeSquare31 f hf g hg u v h

theorem coneSquare_inverse_boundary31 (hCW : CW73FirstDerivedHomInvariant31 k R) (hK : nativePerfectK31 R K)
    (ε : Limit k K K (-1)) (δ : Limit k K' K' (-1))
    (hε : differential k K K (-1) ε = (thetaCycle k (A:=K) (B:=K) (Chain.id (K).cochain)).val)
    (hδ : differential k K' K' (-1) δ = (thetaCycle k (A:=K') (B:=K') (Chain.id (K').cochain)).val) :
    ∃ w : Limit k B A' (-1), differential k B A' (-1) w =
      postLimit31 k (A:=B) (B:=A) (C:=A') u 0 (coneSY_pεi31 k f hf ε) -
      preLimit k (A:=B) (B:=B') (C:=A') v 0 (coneSY_pεi31 k g hg δ) := by
  obtain ⟨b,hb⟩ := actual_native_epsilon_relative_boundary31 k hCW hK α ε δ hε hδ
  let I := preFullChain k (A:=B) (B:=K) (C:=K') ι
  let x : Limit k K K' ((-2 : ℤ)+1) := postLimit31 k (A:=K) (B:=K) (C:=K') α (-1) ε
  let y : Limit k K K' ((-2 : ℤ)+1) := preLimit k (A:=K) (B:=K') (C:=K') α (-1) δ
  have hb' : differential k K K' (-2) b = x-y := hb
  have hd : differential k B K' (-2) (I.app (-2) b) = I.app (-1) (differential k K K' (-2) b) :=
    I.comm (-2) b
  refine ⟨-(postOrdinaryPlusOne31 k (A:=B) (B:=K') (C:=A') p' (-2) (I.app (-2) b)), ?_⟩
  rw [map_neg]
  change -(differential k B A' ((-2 : ℤ)+1)
    (postOrdinaryPlusOne31 k (A:=B) (B:=K') (C:=A') p' (-2) (I.app (-2) b))) = _
  rw [postOrdinaryPlusOne_d31,neg_neg]
  change postOrdinaryPlusOne31 k (A:=B) (B:=K') (C:=A') p' (-1)
      (differential k B K' (-2) (I.app (-2) b)) = _
  rw [hd,hb',map_sub,map_sub]
  exact congrArg₂ (fun a b : Limit k B A' 0 => a-b)
    (coneSquare_left_read31 k f hf g hg u v h ε) (coneSquare_right_read31 k f hf g hg u v h δ)

theorem coneSquare_inverse_HZero31 (hCW : CW73FirstDerivedHomInvariant31 k R) (hK : nativePerfectK31 R K)
    (ε : Limit k K K (-1)) (δ : Limit k K' K' (-1))
    (hε : differential k K K (-1) ε = (thetaCycle k (A:=K) (B:=K) (Chain.id (K).cochain)).val)
    (hδ : differential k K' K' (-1) δ = (thetaCycle k (A:=K') (B:=K') (Chain.id (K').cochain)).val) :
    onH (postFullChain31 k (A:=B) (B:=A) (C:=A') u) 0
        (cls (cochain k B A) 0 (coneSY_pεi_cycle31 k f hf ε hε)) =
      onH (preFullChain k (A:=B) (B:=B') (C:=A') v) 0
        (cls (cochain k B' A') 0 (coneSY_pεi_cycle31 k g hg δ hδ)) := by
  simp only [onH_cls]
  apply (cls_eq _ _).2
  let D := cochain k B A'
  let x : Limit k B A' ((-1 : ℤ)+1) := postLimit31 k (A:=B) (B:=A) (C:=A') u 0 (coneSY_pεi31 k f hf ε)
  let y : Limit k B A' ((-1 : ℤ)+1) := preLimit k (A:=B) (B:=B') (C:=A') v 0 (coneSY_pεi31 k g hg δ)
  let z := x-y
  change z ∈ boundaries D ((-1 : ℤ)+1)
  obtain ⟨w,hw⟩ := coneSquare_inverse_boundary31 k f hf g hg u v h hCW hK ε δ hε hδ
  exact (boundary_at (D:=D) (n:=-1) z).2 ⟨w,hw⟩

#print axioms coneSquare_inverse_boundary31
#print axioms coneSquare_inverse_HZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31
end
