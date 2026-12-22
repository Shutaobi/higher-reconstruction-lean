import HigherReconstruction.ITOrbit
import HigherReconstruction.PeifferSemiLocal

/-! Pass from the actual transported read lines to a single normalized
equation, parametrically in the two represented native windows. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide Periodic
open PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
universe u
set_option maxHeartbeats 180000
attribute [local instance] Series.isLocal Series.isNoetherian

variable {k Λ Γ : Type u} [Field k] [Ring Λ] [Ring Γ] [Algebra k Λ] [Algebra k Γ]
  (W : HAdjoin.Data k Λ) (Z : HAdjoin.Data k Γ)
  [Nontrivial W.words.fragment.H0] [Nontrivial Z.words.fragment.H0]
  (P : Pack k W.words.fragment.H0) (Q : Pack k Z.words.fragment.H0)
  (p : Represents W P) (q : Represents Z Q)
  (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)

theorem nativeSameChoiceEquation_ofOrbit
    (s : (balanced W).Choice) (t : (balanced Z).Choice)
    (h : (P.chart.intrinsic Q.chart φ).change.transportEquiv '' p.line = q.line) :
    ∃ (ε : (Subring.center Q.R)ˣ)
      (f : Z.words.fragment.H0 → Z.words.fragment.H0 → Omega k Q.R),
      (P.chart.intrinsic Q.chart φ).change.Equation
        ((p.coefficient s).cycle s) ((q.coefficient t).cycle t) ε f := by
  let L := P.chart.intrinsic Q.chart φ
  let F : Set P.chart.actions.HH3 → Set Q.chart.actions.HH3 :=
    fun a => L.change.transportEquiv '' a
  have h₁ : F (p.regularLine s s) = F p.line :=
    congrArg F (p.change_sections p s s).symm
  have h₂ : q.line = q.regularLine t t := q.change_sections q t t
  have h' : F (p.regularLine s s) = q.regularLine t t := h₁.trans (h.trans h₂)
  letI := PeifferBar.SemiLocal.dual (O k) Q.chart.dualFrame
  exact (L.change.orbit_iff_equation ((p.coefficient s).cycle s) ((q.coefficient t).cycle t)).mp h'

#print axioms nativeSameChoiceEquation_ofOrbit
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
