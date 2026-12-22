import HigherReconstruction.DiagonalBRTVCWOmegaNativeConeRightInputs31
import HigherReconstruction.DiagonalBRTVCWOmegaOrdinaryPlusOnePostComp31

/-! A typed assembly of the actual right inverse equation. The witness
is the original literal −Q ε i, not a chosen inverse. -/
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
  let dQ : Limit k B B ((-1 : ℤ)+1) := differential k B B (-1) (Qm η)
  let ee : Limit k B B ((-1 : ℤ)+1) := Qz (differential k B (cone f hf) (-1) η)
  let idB : Limit k B B ((-1 : ℤ)+1) := (thetaCycle k (A:=B) (B:=B) (Chain.id B.cochain)).val
  let postP : Limit k B B ((-1 : ℤ)+1) :=
    postLimit31 k (A:=B) (B:=A) (C:=B) f0 0 (coneSY_pεi31 k f hf ε)
  let h := Chain.comp (shiftOneMap31 f0) p
  let pp : Limit k B B ((-1 : ℤ)+1) :=
    postOrdinaryPlusOne31 k (A:=B) (B:=cone f hf) (C:=B) h (-1) η
  have hη : differential k B (cone f hf) (-1) η =
      (thetaCycle k (A:=B) (B:=cone f hf) (coneTargetInChain31 f hf)).val :=
    conePre_i_ε_d31 k f hf ε hε
  have hQ : dQ - ee = pp :=
    rawPostFull_defect31 k (A:=B) (B:=cone f hf) (C:=B) Q h (negativeConeTargetOut_defect31 f hf) (-1) η
  have hc : postP = pp := postPlusOne_comp31 k (A:=B) (B:=cone f hf) (C:=A) (D:=B) p f0 (-1) η
  have hE : ee = -idB := by
    change rawPostFull31 k (A:=B) (B:=cone f hf) (C:=B) (negativeConeTargetOut31 f hf) 0
        (differential k B (cone f hf) (-1) η) = -idB
    rw [hη]
    exact negativeConeTargetOut_theta_i31 k f hf
  refine ⟨Qm η,?_⟩
  change dQ = postP - idB
  have he : dQ = pp + ee := sub_eq_iff_eq_add.mp hQ
  rw [← hc,hE,← sub_eq_add_neg] at he
  exact he

#print axioms coneSY_pεi_right_boundary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31
end
