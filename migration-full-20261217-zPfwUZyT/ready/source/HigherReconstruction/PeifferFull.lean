import HigherReconstruction.PeifferWindowCriterion
import HigherReconstruction.HHCOSWindowThree

/-! # On the full h-adjoined dg algebra the augmentation is h ↦ 0
This agrees, on actual degree-zero cycles, with the balanced-word labels.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

open HHPrimitive HHBarMap.DGSide
namespace Windows
variable {R : Type u} [Ring R] [Algebra k R] (W : GoodDGCut.Model k R)
  (h : DirectSum.IsInternal W.gr.C)

def zeroCycle (x : At.cycles (dg W h).W (dg W h).d 0) : W.even :=
  W.z₀ ((cycles W h 0).symm x)

def zeroCoord : COS.H (dg W h) 0 ≃ₗ[k] W.fragment.H0 :=
  (raw W h 0).symm.trans W.h0Coord

theorem zeroCoord_mk (x : At.cycles (dg W h).W (dg W h).d 0) :
    zeroCoord W h ((At.boundaries (dg W h).W (dg W h).d 0).mkQ x) =
      W.fragment.q (zeroCycle W h x) := by
  obtain ⟨z,rfl⟩ := (cycles W h 0).surjective x
  rw [zeroCoord,LinearEquiv.trans_apply,← raw_mk,LinearEquiv.symm_apply_apply,
    W.h0Coord_mk,zeroCycle,LinearEquiv.symm_apply_apply]

end Windows

open HHPrimitive PeifferLinear PeifferBridge TwoTerm
namespace Adjoined
variable {Λ Γ : Type u} [Ring Λ] [Ring Γ] [Algebra k Λ] [Algebra k Γ]
  (W : HAdjoin.Data k Λ)

def fullH0 : COS.H (full W) 0 ≃ₗ[k] W.words.fragment.H0 :=
  (Windows.raw W.cutModel (Windows.signedInternal W) 0).symm.trans W.h0InWords

theorem fullH0_raw (z : W.cutModel.rawH 0) :
    fullH0 W (Windows.raw W.cutModel (Windows.signedInternal W) 0 z) = W.h0InWords z := by
  rw [fullH0,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem fullH0_natural (z : COS.H (full W) 0) :
    windowH0 W ((full W).windowEquiv (by decide : (-1:ℤ) ≤ 0) le_rfl z) = fullH0 W z := by
  obtain ⟨q,rfl⟩ := (Windows.raw W.cutModel (Windows.signedInternal W) 0).surjective z
  exact (windowH0_raw W q).trans (fullH0_raw W q).symm

def aug : W.Q →ₐ[k] W.words.fragment.H0 :=
  W.eval W.words.fragment.q 0 (mul_zero _) (zero_mul _)

theorem aug_coeff (a : Λ) : aug W (W.i a) = W.words.fragment.q a :=
  W.eval_i _ _ _ _ _

theorem aug_h : aug W W.hc = 0 := W.eval_hc _ _ _ _

theorem aug_e : W.words.fragment.q W.e = 0 :=
  (W.words.fragment.q_zero W.e).mpr ⟨W.words.h,W.words.dh⟩

theorem aug_d (x : W.Q) : aug W ((full W).d x) = 0 :=
  (W.dg_eval W.words.fragment.q 0 (mul_zero _) (zero_mul _) (AlgHom.id _ _) 0
    (by intros; simp) (fun _ => rfl) (by simp) (fun _ => rfl) (aug_e W).symm x).2.symm

theorem aug_grade {i : ℤ} (hi : i ≠ 0) {x : W.Q} (hx : x ∈ (full W).W i) : aug W x = 0 := by
  by_cases pos : 0 < i
  · rw [full_nonpositive W i pos,Submodule.mem_bot] at hx
    rw [hx,map_zero]
  change x ∈ W.signedPiece i at hx
  rw [W.signed_nonpos (by omega)] at hx
  have ne : i.natAbs ≠ 0 := by omega
  generalize i.natAbs = n at hx ne
  cases n with
  | zero => exact False.elim (ne rfl)
  | succ n =>
    have h : W.piece (n+1) ≤ LinearMap.ker (aug W).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,rfl⟩
      cases w with
      | more a w =>
        change aug W (W.i a * W.hc * W.word w) = 0
        rw [map_mul,map_mul,aug_h,mul_zero,zero_mul]
    exact h hx

theorem balanced_aug (a : W.cutModel.even) :
    W.cutH0.symm (W.cutModel.fragment.q a) = aug W a.val := by
  let b := W.toWords.even a
  have h : W.i b = a.val := congrArg (fun u : W.cutModel.even => u.val) (W.fromTo_even a)
  exact ((W.toWords.onH0_q a).trans (aug_coeff W b).symm).trans (congrArg (aug W) h)

set_option maxHeartbeats 500000 in
theorem fullH0_mk (x : At.cycles (full W).W (full W).d 0) :
    fullH0 W ((At.boundaries (full W).W (full W).d 0).mkQ x) = aug W x.val :=
  (congrArg W.cutH0.symm (Windows.zeroCoord_mk W.cutModel (Windows.signedInternal W) x)).trans
    (balanced_aug W (Windows.zeroCycle W.cutModel (Windows.signedInternal W) x))

#print axioms fullH0_natural
#print axioms aug_grade
#print axioms aug_d
#print axioms fullH0_mk
end Adjoined
end HigherReconstruction.PeifferBar

