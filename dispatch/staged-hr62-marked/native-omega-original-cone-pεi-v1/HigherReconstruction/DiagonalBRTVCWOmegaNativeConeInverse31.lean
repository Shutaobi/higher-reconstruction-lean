import HigherReconstruction.DiagonalBRTVCWOmegaOrdinaryPlusOnePost31
import HigherReconstruction.DiagonalBRTVBoundedNativeCone31

/-! The actual p and i of the original bounded cone, with the projected
degree +1 arrow regarded as a native map to A[1]. With a genuine
degree -1 ε killing the original cone identity in the actual SY
colimit, the concrete cochain p ε i is closed. This is not yet an
identification with a Word image along an arbitrary embedding. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31

open DiagonalTower (Chain)
open BoundedCoh (shiftOne31 Homogeneous delta delta_zero_iff)
open BoundedCoh.NativeCone31 (cone sourceOut targetIn targetIn_closed)
open BoundedSingularHom (Limit differential j thetaCycle)
open BoundedSingularPre (preFullChain preLimit pre_j)
open BoundedSingularPostStage (postFullChain31 post_singular_theta31)
open OmegaTargetShift31 (shiftTargetFull31 postOrdinaryPlusOne31 postOrdinaryPlusOne_d31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

def coneTargetInChain31 (f : Homogeneous A B 0) (hf : delta 0 f = 0) :
    Chain B.cochain (cone f hf).cochain where
  app i := targetIn f hf i
  comm i x := (delta_zero_iff _).mp (targetIn_closed f hf) i x

def coneSourceOutChain31 (f : Homogeneous A B 0) (hf : delta 0 f = 0) :
    Chain (cone f hf).cochain (shiftOne31 A).cochain where
  app i := sourceOut f hf i
  comm _ _ := rfl

theorem coneSlots_theta_zero31 (f : Homogeneous A B 0) (hf : delta 0 f = 0) :
    (thetaCycle k (A:=B) (B:=shiftOne31 A)
      (Chain.comp (coneSourceOutChain31 f hf) (coneTargetInChain31 f hf))).val = 0 := by
  have h : BoundedTheta.thetaChain k (A:=B) (B:=shiftOne31 A)
        (Chain.comp (coneSourceOutChain31 f hf) (coneTargetInChain31 f hf)) = 0 := by
    funext p i
    cases p with
    | zero =>
      apply LinearMap.ext
      intro x
      rfl
    | succ p => simp only [BoundedTheta.thetaChain, BoundedTheta.thetaHomogeneous_positive, Pi.zero_apply]
  change j k B (shiftOne31 A) 0 0 _ = 0
  rw [h,map_zero]

theorem cone_postPlusOne_i_zero31 (f : Homogeneous A B 0) (hf : delta 0 f = 0) :
    postOrdinaryPlusOne31 k (A:=B) (B:=cone f hf) (C:=A) (coneSourceOutChain31 f hf) 0
      (thetaCycle k (A:=B) (B:=cone f hf) (coneTargetInChain31 f hf)).val = 0 := by
  change shiftTargetFull31 k B A 0 ((postFullChain31 k (A:=B) (B:=cone f hf) (C:=shiftOne31 A)
      (coneSourceOutChain31 f hf)).app 0
      (thetaCycle k (A:=B) (B:=cone f hf) (coneTargetInChain31 f hf)).val) = 0
  rw [post_singular_theta31, coneSlots_theta_zero31, map_zero]

private theorem pre_theta_unit_value31 (f : Chain A.cochain B.cochain) :
    (preFullChain k (A:=A) (B:=B) (C:=B) f).app 0
        (thetaCycle k (A:=B) (B:=B) (Chain.id B.cochain)).val =
      (thetaCycle k (A:=A) (B:=B) f).val := by
  change preLimit k (A:=A) (B:=B) (C:=B) f 0
      (j k B B 0 0 (BoundedTheta.thetaChain k (A:=B) (B:=B) (Chain.id B.cochain))) =
    j k A B 0 0 (BoundedTheta.thetaChain k (A:=A) (B:=B) f)
  rw [pre_j]
  exact congrArg (j k A B 0 0)
    (BoundedFirstYPre.pre_thetaChain k (A:=A) (B:=B) (C:=B) f (Chain.id B.cochain))

def coneSY_pεi31 (f : Homogeneous A B 0) (hf : delta 0 f = 0)
    (ε : Limit k (cone f hf) (cone f hf) (-1)) : Limit k B A 0 :=
  postOrdinaryPlusOne31 k (A:=B) (B:=cone f hf) (C:=A) (coneSourceOutChain31 f hf) (-1)
    ((preFullChain k (A:=B) (B:=cone f hf) (C:=cone f hf) (coneTargetInChain31 f hf)).app (-1) ε)

theorem coneSY_pεi_closed31 (f : Homogeneous A B 0) (hf : delta 0 f = 0)
    (ε : Limit k (cone f hf) (cone f hf) (-1))
    (hε : differential k (cone f hf) (cone f hf) (-1) ε =
      (thetaCycle k (A:=cone f hf) (B:=cone f hf) (Chain.id (cone f hf).cochain)).val) :
    differential k B A 0 (coneSY_pεi31 k f hf ε) = 0 := by
  let ι := coneTargetInChain31 f hf
  let F := preFullChain k (A:=B) (B:=cone f hf) (C:=cone f hf) ι
  change differential k B A ((-1)+1)
      (postOrdinaryPlusOne31 k (A:=B) (B:=cone f hf) (C:=A) (coneSourceOutChain31 f hf) (-1) (F.app (-1) ε)) = 0
  rw [postOrdinaryPlusOne_d31]
  change -(postOrdinaryPlusOne31 k (A:=B) (B:=cone f hf) (C:=A) (coneSourceOutChain31 f hf) 0
      (differential k B (cone f hf) (-1) (F.app (-1) ε))) = 0
  have hp : differential k B (cone f hf) (-1) (F.app (-1) ε) =
      F.app 0 (differential k (cone f hf) (cone f hf) (-1) ε) := F.comm (-1) ε
  have hι : F.app 0 (thetaCycle k (A:=cone f hf) (B:=cone f hf) (Chain.id (cone f hf).cochain)).val =
      (thetaCycle k (A:=B) (B:=cone f hf) (coneTargetInChain31 f hf)).val :=
    pre_theta_unit_value31 k ι
  rw [hp,hε,hι,cone_postPlusOne_i_zero31,neg_zero]

#print axioms coneSlots_theta_zero31
#print axioms cone_postPlusOne_i_zero31
#print axioms coneSY_pεi_closed31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31
end
