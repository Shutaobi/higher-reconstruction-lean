import HigherReconstruction.IVAlpha

/-!
# Return from any temporary chart to the given coefficient chart over the identity on H⁰
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000

open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open ResidueDual ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) (P : Pack k W.words.fragment.H0)



namespace Represents
variable {W P} (p : Represents W P) (Q : Pack k W.words.fragment.H0)

def rechart : Represents W Q where
  e := p.e.trans (P.chart.intrinsic Q.chart AlgEquiv.refl).dual
  left := by
    intro a x
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,p.left]
    exact (P.chart.intrinsic Q.chart AlgEquiv.refl).change.coeff.left a (p.e x)
  right := by
    intro x a
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,p.right]
    exact (P.chart.intrinsic Q.chart AlgEquiv.refl).change.coeff.right (p.e x) a

theorem rechart_apply (x : COS.H (full W) (-1)) (z : Principal k P.R) :
    Omega.unwrap ((p.rechart Q).e x) ((P.chart.intrinsic Q.chart AlgEquiv.refl).loc z) =
      Omega.unwrap (p.e x) z :=
  (P.chart.intrinsic Q.chart AlgEquiv.refl).dual_apply _ _
end Represents

namespace Alignment
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

variable {R : Type u} [Ring R] [Algebra k R] {L : AlgebraDG k}
  (b : Booth (full W) L) (p : Period L) (m : Mark L R)
  (F : Pack k R) {C : ResidueDual.Chart k F.R}
  (d : ResidueDual.Chart.Duality F.chart C (p.folded m).actions)

abbrev temporary := F.relabel (alpha W b m).symm

variable [Nontrivial W.words.fragment.H0] (s : (balanced W).Choice)

def inChart : ResidueDual.Chart.Duality (temporary W b m F).chart C (Kernel.actions s) :=
  BarRead.duality W b p m (alpha W b m) s d (alpha_apply W b m)

def returned : Represents W P :=
  (Represents.fromBalanced W (temporary W b m F) (inChart W b p m F d s)).rechart P

theorem exact_value (x : LinearMap.ker (balanced W).bd) (z : Principal k F.R) :
    Omega.unwrap ((returned W P b p m F d s).e (BarRead.negative W x))
      (((temporary W b m F).chart.intrinsic P.chart AlgEquiv.refl).loc z) =
    Omega.unwrap (d.omega (BarRead.folded W b p m x)) z := by
  rw [returned,Represents.rechart_apply]
  change Omega.unwrap (d.omega (BarRead.folded W b p m
    ((BarRead.negative W).symm (BarRead.negative W x)))) z = _
  rw [LinearEquiv.symm_apply_apply]

#print axioms Represents.rechart
#print axioms Represents.rechart_apply
#print axioms inChart
#print axioms returned
#print axioms exact_value
end Alignment

end HigherReconstruction.PeifferBar.Adjoined.Modifying

