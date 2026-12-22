import HigherReconstruction.PeifferLiteralNativeTaylorGammaCoefficientJoin

/-! Generic readback of a single native vacuum residue. Keep W a local
variable when eliminating the dependent witness; no unfolding of a Corner
chart, comparison equivalence, or transported fraction is needed here. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open BarTriangular BarCoderivation BarVariation BarStageRestriction HHPrimitive HHPrimitive.COS HHBarMap
open PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
open ResidueDual ResidueDual.Series
universe u
set_option maxHeartbeats 120000

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
  {P : Pack k W.words.fragment.H0} (p : Represents W P)

def NativeGammaResidualClaim (t : (balanced W).Choice)
    (a b c : W.words.fragment.H0) (r : W.Q) (ev : Omega k P.R → k)
    (s s' : k) : Prop :=
  ∃ (q : W.piece 1) (hq : W.d q.val = 0), q.val = r ∧
    s - ev (((p.coefficient t).cycle t).val a b c) =
      s' - ev (p.e (Periodic.cls (full W) (-1) (_root_.HigherReconstruction.D5Contact.Formal.Geometry.BarRead.word W (actualVacuumCycle W q hq))))

theorem nativeGammaResidualClaim_of (t : (balanced W).Choice)
    (a b c : W.words.fragment.H0) (r : W.Q) (ev : Omega k P.R → k)
    (s s' : k) (hs : s = s') (ht : ActualVacuumCoefficientClaim W p t a b c r) :
    NativeGammaResidualClaim W p t a b c r ev s s' := by
  obtain ⟨q,hq,hqr,hqread⟩ := ht
  exact ⟨q,hq,hqr,congrArg₂ (fun l m : k => l - m) hs (congrArg ev hqread)⟩

#print axioms nativeGammaResidualClaim_of
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
