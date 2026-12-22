import HigherReconstruction.DiagonalBRTVCWOmegaNativeConeJPTheta31
import HigherReconstruction.DiagonalBRTVCWOmegaOrdinaryInterchange31
import HigherReconstruction.DiagonalBRTVCWOmegaSourceShiftPreNaturality31

/-! The other actual inverse equation for the original cone arrow.
The genuine primitive is p ε J, with J the original degree−1 cone
inclusion. The minus signs come from that right action and the odd
left postcomposition by p. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31

open DiagonalTower (Chain)
open BoundedCoh (Homogeneous delta shiftOne31 shiftOneMap31)
open BoundedCoh.NativeCone31 (cone)
open BoundedSingularHom (Limit differential thetaCycle)
open BoundedSingularPre (preLimit)
open BoundedExterior (exteriorSign)
open OmegaRawPreFamily31 (rawPreFull31 rawPreFull_defect31)
open OmegaSourceShift31 (shiftSourceBackFull31 shiftSourceBackFull_d31 preOrdinaryPlusOne31 prePlus_shifted_back31)
open OmegaTargetShift31 (postOrdinaryPlusOne31 postOrdinaryPlusOne_d31 ordinaryPre_comp31 postPlusOne_pre31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

theorem coneSY_pεi_left_boundary31 (f : Homogeneous A B 0) (hf : delta 0 f = 0)
    (ε : Limit k (cone f hf) (cone f hf) (-1))
    (hε : differential k (cone f hf) (cone f hf) (-1) ε =
      (thetaCycle k (A:=cone f hf) (B:=cone f hf) (Chain.id (cone f hf).cochain)).val) :
    ∃ w : Limit k A A (-1), differential k A A (-1) w =
      preLimit k (A:=A) (B:=B) (C:=A) (coneMarkedArrowChain31 f hf) 0 (coneSY_pεi31 k f hf ε) -
        (show Limit k A A 0 from (thetaCycle k (A:=A) (B:=A) (Chain.id A.cochain)).val) := by
  let K := cone f hf
  let J := coneSourceInShifted31 f hf
  let f0 := coneMarkedArrowChain31 f hf
  let ι := coneTargetInChain31 f hf
  let p := coneSourceOutChain31 f hf
  let θ := (thetaCycle k (A:=K) (B:=K) (Chain.id K.cochain)).val
  let I := Chain.comp ι f0
  let ηs : Limit k (shiftOne31 A) K ((-2 : ℤ)+1) := rawPreFull31 k (A:=shiftOne31 A) (B:=K) (C:=K) J (-1) ε
  let η := shiftSourceBackFull31 k A K (-2) ηs
  let ζ : Limit k (shiftOne31 A) K ((-1 : ℤ)+1) := rawPreFull31 k (A:=shiftOne31 A) (B:=K) (C:=K) J 0 θ
  let u : Limit k (shiftOne31 A) K ((-1 : ℤ)+1) := preOrdinaryPlusOne31 k (A:=shiftOne31 A) (B:=K) (C:=K) (shiftOneMap31 I) (-1) ε
  let γ : Limit k A K ((-2 : ℤ)+1) := shiftSourceBackFull31 k A K (-1) ζ
  let z : Limit k A K ((-2 : ℤ)+1) := preLimit k (A:=A) (B:=K) (C:=K) I (-1) ε
  have hsgn : exteriorSign k (-1) = -1 := by norm_num [exteriorSign]
  have hraw : differential k (shiftOne31 A) K (-1) ηs - ζ = -u := by
    have h := rawPreFull_defect31 k (C:=K) J (shiftOneMap31 I) (coneSourceInShifted_defect31 f hf) (-1) ε
    rw [hsgn, neg_one_smul, hε] at h
    exact h
  have hraw' : differential k (shiftOne31 A) K (-1) ηs = ζ - u := by
    rw [sub_eq_add_neg]
    exact (sub_eq_iff_eq_add.mp hraw).trans (add_comm _ _)
  have hη : differential k A K (-2) η = γ - z := by
    calc
      _ = shiftSourceBackFull31 k A K (-1) (differential k (shiftOne31 A) K (-1) ηs) :=
        shiftSourceBackFull_d31 k A K (-2) ηs
      _ = shiftSourceBackFull31 k A K (-1) (ζ - u) :=
        congrArg (shiftSourceBackFull31 k A K (-1)) hraw'
      _ = _ := by
        rw [map_sub]
        exact congrArg (fun w => γ - w) (prePlus_shifted_back31 k (C:=K) I (-1) ε)
  have hz : postOrdinaryPlusOne31 k (A:=A) (B:=K) (C:=A) p (-1) z =
      preLimit k (A:=A) (B:=B) (C:=A) f0 0 (coneSY_pεi31 k f hf ε) := by
    change postOrdinaryPlusOne31 k (A:=A) (B:=K) (C:=A) p (-1)
      (preLimit k (A:=A) (B:=K) (C:=K) (Chain.comp ι f0) (-1) ε) = _
    rw [← ordinaryPre_comp31, postPlusOne_pre31]
    rfl
  refine ⟨postOrdinaryPlusOne31 k (A:=A) (B:=K) (C:=A) p (-2) η, ?_⟩
  change differential k A A ((-2 : ℤ)+1)
    (postOrdinaryPlusOne31 k (A:=A) (B:=K) (C:=A) p (-2) η) = _
  rw [postOrdinaryPlusOne_d31]
  change -(postOrdinaryPlusOne31 k (A:=A) (B:=K) (C:=A) p (-1) (differential k A K (-2) η)) = _
  rw [hη, map_sub, neg_sub, hz]
  exact congrArg (fun w : Limit k A A 0 =>
      preLimit k (A:=A) (B:=B) (C:=A) f0 0 (coneSY_pεi31 k f hf ε) - w)
    (coneJ_then_p_theta31 k f hf)

#print axioms coneSY_pεi_left_boundary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31
end
