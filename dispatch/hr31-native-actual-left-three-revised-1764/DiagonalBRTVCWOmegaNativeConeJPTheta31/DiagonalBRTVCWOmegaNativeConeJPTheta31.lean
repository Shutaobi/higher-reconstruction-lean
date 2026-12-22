import HigherReconstruction.DiagonalBRTVCWOmegaNativeConeSourceJ31
import HigherReconstruction.DiagonalBRTVCWOmegaRawPreDefectFull31
import HigherReconstruction.DiagonalBRTVCWOmegaSourceShiftInverseFull31

/-! The actual Ω-colimit row calculation pJ = id_A, with Θ of the
original cone identity in arity zero. This uses the reindexed literal
J and p in the original native cone, including the dependent casts. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31

open DiagonalTower (Chain)
open BoundedCoh (Homogeneous delta castComponent castComponent_trans shiftOne31)
open BoundedCoh.NativeCone31 (cone)
open BoundedSingularStage (idx Carrier)
open BoundedSingularInternal (pre_idx post_idx)
open BoundedSingularHom (Limit j thetaCycle)
open BoundedSingularPostStage (postStage31)
open OmegaRawPreFamily31 (rawPreFull31 rawPreFull_j31 rawPreLinear31 rawPreStage31)
open OmegaSourceShift31 (shiftSourceBackFull31 shiftSourceBackFull_j31 shiftSourceBackLinear31
  shiftSourceBackRows31 backSource_row31)
open OmegaTargetShift31 (postOrdinaryPlusOne31 postOrdinaryPlusOne_j31 postOrdinaryPlusOne_row31
  shiftTargetLinear31 targetShiftTerm31)
open GenericRaw (eps eps_zero)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

private theorem coneSourceJ_positiveRow31 (f : Homogeneous A B 0) (hf : delta 0 f = 0)
    (p : ℕ) (i : ℤ) :
    rawPreLinear31 k (A:=shiftOne31 A) (B:=cone f hf) (C:=cone f hf) (coneSourceInShifted31 f hf) 0 0
        (BoundedTheta.thetaChain k (A:=cone f hf) (B:=cone f hf) (Chain.id (cone f hf).cochain)) (p+1) i = 0 := by
  change (BoundedTheta.thetaChain k (A:=cone f hf) (B:=cone f hf) (Chain.id (cone f hf).cochain) (p+1) i).comp _ = 0
  simp only [BoundedTheta.thetaChain, BoundedTheta.thetaHomogeneous_positive, LinearMap.zero_comp]

theorem coneJ_then_p_theta31 (f : Homogeneous A B 0) (hf : delta 0 f = 0) :
    postOrdinaryPlusOne31 k (A:=A) (B:=cone f hf) (C:=A) (coneSourceOutChain31 f hf) (-1)
        (shiftSourceBackFull31 k A (cone f hf) (-1)
          (rawPreFull31 k (A:=shiftOne31 A) (B:=cone f hf) (C:=cone f hf) (coneSourceInShifted31 f hf) 0
            (thetaCycle k (A:=cone f hf) (B:=cone f hf) (Chain.id (cone f hf).cochain)).val)) =
      (thetaCycle k (A:=A) (B:=A) (Chain.id A.cochain)).val := by
  let K := cone f hf
  let a := BoundedTheta.thetaChain k (A:=K) (B:=K) (Chain.id K.cochain)
  let a0 : Carrier k (shiftOne31 A) K 0 ((-1 : ℤ)+1) :=
    rawPreLinear31 k (A:=shiftOne31 A) (B:=K) (C:=K) (coneSourceInShifted31 f hf) 0 0 a
  let b0 := shiftSourceBackLinear31 k A K (-1) 0 a0
  let p0 := coneSourceOutChain31 f hf
  change postOrdinaryPlusOne31 k (A:=A) (B:=K) (C:=A) p0 (-1)
      (shiftSourceBackFull31 k A K (-1)
        (rawPreFull31 k (A:=shiftOne31 A) (B:=K) (C:=K) (coneSourceInShifted31 f hf) 0 (j k K K 0 0 a))) =
    j k A A 0 0 (BoundedTheta.thetaChain k (A:=A) (B:=A) (Chain.id A.cochain))
  rw [rawPreFull_j31]
  change postOrdinaryPlusOne31 k (A:=A) (B:=K) (C:=A) p0 (-1)
      (shiftSourceBackFull31 k A K (-1) (j k (shiftOne31 A) K ((-1 : ℤ)+1) 0 a0)) = _
  rw [shiftSourceBackFull_j31, postOrdinaryPlusOne_j31]
  apply congrArg (j k A A 0 0)
  change shiftTargetLinear31 k A A (-1) 0
      (postStage31 k (A:=A) (B:=K) (C:=shiftOne31 A) p0 (-1) 0 b0) =
    BoundedTheta.thetaChain k (A:=A) (B:=A) (Chain.id A.cochain)
  funext p i
  let h : (i-1)+1 = i := by omega
  rw [postOrdinaryPlusOne_row31]
  change eps k 0 • (targetShiftTerm31 k A (-1) p 0 i).comp
      ((atStage k (M:=K.term (idx (-1) p 0 i)) (N:=(shiftOne31 A).term (idx (-1) p 0 i))
        0 (p0.app (idx (-1) p 0 i))).comp (shiftSourceBackRows31 k A K (-1) 0 a0 p i)) =
    BoundedTheta.thetaChain k (A:=A) (B:=A) (Chain.id A.cochain) p i
  rw [backSource_row31 k A K (-1) p 0 a0 h]
  cases p with
  | zero =>
    apply LinearMap.ext
    intro x
    simp only [eps_zero, one_smul, LinearMap.comp_apply]
    let e : i-1 = idx (-1) 0 0 i :=
      (pre_idx (-1) 0 0 (i-1)).symm.trans (congrArg (idx (-1) 0 0) h)
    let e' : idx (-1) 0 0 i + 1 = i := post_idx (-1) 0 0 i
    change castComponent A e'
        ((castComponent K e ((0 : B.cochain.X (i-1)),castComponent A h.symm x)).2) = x
    rw [coneCast_snd31, castComponent_trans, castComponent_trans]
    rfl
  | succ p =>
    have hz : a0 (p+1) (i-1) = 0 := coneSourceJ_positiveRow31 k f hf p (i-1)
    rw [hz]
    simp only [BoundedTheta.thetaChain, BoundedTheta.thetaHomogeneous_positive,
      LinearMap.zero_comp, LinearMap.comp_zero, smul_zero]

#print axioms coneJ_then_p_theta31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31
end
