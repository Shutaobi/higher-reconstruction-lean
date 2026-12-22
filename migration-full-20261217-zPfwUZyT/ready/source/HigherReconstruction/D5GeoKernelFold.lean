import HigherReconstruction.D5GeoKernelActions
import HigherReconstruction.D5GeoBoothMark
import HigherReconstruction.D5GeoFoldActions
/-! Identify the balanced kernel with the odd piece of the period
quotient, via the *same* Booth arrow and both bimodule actions. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace BarRead
open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide Periodic PeriodFold
open PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 7600

attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
variable {R : Type u} [Ring R] [Algebra k R]
    {L : AlgebraDG k} (b : Booth (full W) L)
    (p : Period L) (m : Mark L R) (e : W.words.fragment.H0 ≃ₐ[k] R)
    (u : ∀ x, e (fullH0 W x) = m.label (b.xi.onH 0 x))
    (s : (balanced W).Choice)

def folded : LinearMap.ker (balanced W).bd ≃ₗ[k] (p.folded m).B :=
  (negative W).trans (Along.odd b p m)

theorem folded_word (z : W.words.fragment.Z) :
    (folded W b p m (W.words.fragment.projectCycles z)).val =
      p.π (-1) (b.xi.onH (-1) (cls (full W) (-1) (word W z))) := by
  rw [folded,LinearEquiv.trans_apply,negative_mk,Along.odd_apply]

include u in
omit [Nontrivial W.words.fragment.H0] in
theorem lift_mark (a : W.words.fragment.H0) :
    (fullH0 W).symm a = (Along.source b m).label.symm (e a) := by
  apply (Along.source b m).label.injective
  rw [Along.source_apply,←u,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

include u in
theorem folded_left (a : W.words.fragment.H0) (x : LinearMap.ker (balanced W).bd) :
    folded W b p m ((Kernel.actions s).left a x) =
      (p.folded m).actions.left (e a) (folded W b p m x) := by
  rw [folded,LinearEquiv.trans_apply,LinearEquiv.trans_apply,BarRead.left,lift_mark W b m e u,
    Along.odd_left,Odd.Fold.action_L]

include u in
theorem folded_right (x : LinearMap.ker (balanced W).bd) (a : W.words.fragment.H0) :
    folded W b p m ((Kernel.actions s).right x a) =
      (p.folded m).actions.right (folded W b p m x) (e a) := by
  rw [folded,LinearEquiv.trans_apply,LinearEquiv.trans_apply,BarRead.right,lift_mark W b m e u,
    Along.odd_right,Odd.Fold.action_D]

end BarRead
end HigherReconstruction.D5Contact.Formal.Geometry
