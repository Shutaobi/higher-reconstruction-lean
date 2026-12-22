import HigherReconstruction.DiagonalBRTVCWOmegaNativeConeInverse31
import HigherReconstruction.DiagonalBRTVCWOmegaRawPostDefectFull31
import HigherReconstruction.DiagonalBRTVCWOmegaOrdinaryPlusOnePostComp31

/-! One actual inverse equation for the original cone arrow in the full
Chen--Wang model. It uses the *unclosed* negative original projection
−Q, whose defect is the literal f[1] p, and the actual Ω-colimit ε.
No comparison functor, cone condition, or arbitrary cup is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31

open DiagonalTower (Chain)
open BoundedCoh (Homogeneous delta delta_zero_iff shiftOne31 shiftOneMap31)
open BoundedCoh.NativeCone31 (cone targetOut)
open BoundedSingularHom (cochain Limit differential j thetaCycle)
open BoundedSingularPre (preFullChain preLimit pre_j)
open BoundedSingularPostStage (postLimit31)
open OmegaRawPostFamily31 (Family0 DefectEq31 rawPostFull31 rawPostFull_j31 rawPostStage31 rawPostFull_defect31)
open OmegaTargetShift31 (postOrdinaryPlusOne31 postPlusOne_comp31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

def coneMarkedArrowChain31 (f : Homogeneous A B 0) (hf : delta 0 f = 0) :
    Chain A.cochain B.cochain where
  app i := f i
  comm i x := (delta_zero_iff f).mp hf i x

def negativeConeTargetOut31 (f : Homogeneous A B 0) (hf : delta 0 f = 0) :
    Family0 (cone f hf) B :=
  fun j => -(targetOut f hf j)

theorem negativeConeTargetOut_defect31 (f : Homogeneous A B 0) (hf : delta 0 f = 0) :
    DefectEq31 (negativeConeTargetOut31 f hf)
      (Chain.comp (shiftOneMap31 (coneMarkedArrowChain31 f hf)) (coneSourceOutChain31 f hf)) := by
  intro j x
  let xB : B.cochain.X j := x.1
  let xA : A.cochain.X (j+1) := x.2
  let fx : B.cochain.X (j+1) := (coneMarkedArrowChain31 f hf).app (j+1) xA
  change B.cochain.d j (-xB) - (-(B.cochain.d j xB + fx)) = fx
  rw [map_neg]
  abel

theorem negativeConeTargetOut_theta_i31 (f : Homogeneous A B 0) (hf : delta 0 f = 0) :
    rawPostFull31 k (A:=B) (B:=cone f hf) (C:=B) (negativeConeTargetOut31 f hf) 0
        (thetaCycle k (A:=B) (B:=cone f hf) (coneTargetInChain31 f hf)).val =
      -(thetaCycle k (A:=B) (B:=B) (Chain.id B.cochain)).val := by
  change rawPostFull31 k (A:=B) (B:=cone f hf) (C:=B) (negativeConeTargetOut31 f hf) 0
      (j k B (cone f hf) 0 0 (BoundedTheta.thetaChain k (A:=B) (B:=cone f hf) (coneTargetInChain31 f hf))) =
    -(j k B B 0 0 (BoundedTheta.thetaChain k (A:=B) (B:=B) (Chain.id B.cochain)))
  rw [rawPostFull_j31, ← map_neg]
  apply congrArg (j k B B 0 0)
  change rawPostStage31 k (A:=B) (B:=cone f hf) (C:=B) (negativeConeTargetOut31 f hf) 0 0
      (BoundedTheta.thetaChain k (A:=B) (B:=cone f hf) (coneTargetInChain31 f hf)) =
    -(BoundedTheta.thetaChain k (A:=B) (B:=B) (Chain.id B.cochain))
  funext p i
  cases p with
  | zero =>
    apply LinearMap.ext
    intro x
    rfl
  | succ p =>
    simp only [rawPostStage31,BoundedTheta.thetaChain,BoundedTheta.thetaHomogeneous_positive,
      LinearMap.comp_zero,Pi.neg_apply,neg_zero]

theorem conePre_i_ε_d31 (f : Homogeneous A B 0) (hf : delta 0 f = 0)
    (ε : Limit k (cone f hf) (cone f hf) (-1))
    (hε : differential k (cone f hf) (cone f hf) (-1) ε =
      (thetaCycle k (A:=cone f hf) (B:=cone f hf) (Chain.id (cone f hf).cochain)).val) :
    differential k B (cone f hf) (-1)
        (preLimit k (A:=B) (B:=cone f hf) (C:=cone f hf) (coneTargetInChain31 f hf) (-1) ε) =
      (thetaCycle k (A:=B) (B:=cone f hf) (coneTargetInChain31 f hf)).val := by
  let ι := coneTargetInChain31 f hf
  let F := preFullChain k (A:=B) (B:=cone f hf) (C:=cone f hf) ι
  change differential k B (cone f hf) (-1) (F.app (-1) ε) = _
  calc
    _ = F.app 0 (differential k (cone f hf) (cone f hf) (-1) ε) := F.comm (-1) ε
    _ = _ := by
      rw [hε]
      change preLimit k (A:=B) (B:=cone f hf) (C:=cone f hf) ι 0
          (j k (cone f hf) (cone f hf) 0 0
            (BoundedTheta.thetaChain k (A:=cone f hf) (B:=cone f hf) (Chain.id (cone f hf).cochain))) =
        j k B (cone f hf) 0 0 (BoundedTheta.thetaChain k (A:=B) (B:=cone f hf) ι)
      rw [pre_j]
      exact congrArg (j k B (cone f hf) 0 0)
        (BoundedFirstYPre.pre_thetaChain k (A:=B) (B:=cone f hf) (C:=cone f hf) ι (Chain.id (cone f hf).cochain))

theorem coneSY_pεi_right_boundary31 (f : Homogeneous A B 0) (hf : delta 0 f = 0)
    (ε : Limit k (cone f hf) (cone f hf) (-1))
    (hε : differential k (cone f hf) (cone f hf) (-1) ε =
      (thetaCycle k (A:=cone f hf) (B:=cone f hf) (Chain.id (cone f hf).cochain)).val) :
    ∃ w : Limit k B B (-1), differential k B B (-1) w =
      postLimit31 k (A:=B) (B:=A) (C:=B) (coneMarkedArrowChain31 f hf) 0 (coneSY_pεi31 k f hf ε) -
        (show Limit k B B 0 from (thetaCycle k (A:=B) (B:=B) (Chain.id B.cochain)).val) := by
  let η : Limit k B (cone f hf) (-1) :=
    preLimit k (A:=B) (B:=cone f hf) (C:=cone f hf) (coneTargetInChain31 f hf) (-1) ε
  let Q := negativeConeTargetOut31 f hf
  let f0 := coneMarkedArrowChain31 f hf
  let p := coneSourceOutChain31 f hf
  let Qm := rawPostFull31 k (A:=B) (B:=cone f hf) (C:=B) Q (-1)
  let Qz := rawPostFull31 k (A:=B) (B:=cone f hf) (C:=B) Q 0
  let dQ : Limit k B B 0 := differential k B B (-1) (Qm η)
  let ee : Limit k B B 0 := Qz (differential k B (cone f hf) (-1) η)
  let idB : Limit k B B 0 := (thetaCycle k (A:=B) (B:=B) (Chain.id B.cochain)).val
  let postP : Limit k B B 0 := postLimit31 k (A:=B) (B:=A) (C:=B) f0 0 (coneSY_pεi31 k f hf ε)
  let pp : Limit k B B 0 :=
    postOrdinaryPlusOne31 k (A:=B) (B:=cone f hf) (C:=B) (Chain.comp (shiftOneMap31 f0) p) (-1) η
  have hη : differential k B (cone f hf) (-1) η =
      (thetaCycle k (A:=B) (B:=cone f hf) (coneTargetInChain31 f hf)).val :=
    conePre_i_ε_d31 k f hf ε hε
  have hQ : dQ - ee = pp :=
    rawPostFull_defect31 k (A:=B) Q _ (negativeConeTargetOut_defect31 f hf) (-1) η
  have hc : postP = pp := postPlusOne_comp31 k (A:=B) p f0 (-1) η
  have hE : ee = -idB := by
    change rawPostFull31 k (A:=B) (B:=cone f hf) (C:=B) (negativeConeTargetOut31 f hf) 0
        (differential k B (cone f hf) (-1) η) = -idB
    rw [hη]
    exact negativeConeTargetOut_theta_i31 k f hf
  refine ⟨Qm η,?_⟩
  change dQ = postP - idB
  calc
    dQ = (dQ-ee) + ee := by abel
    _ = postP + ee := by rw [hQ, ← hc]
    _ = postP - idB := by rw [hE, sub_eq_add_neg]

#print axioms negativeConeTargetOut_defect31
#print axioms negativeConeTargetOut_theta_i31
#print axioms conePre_i_ε_d31
#print axioms coneSY_pεi_right_boundary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31
end
