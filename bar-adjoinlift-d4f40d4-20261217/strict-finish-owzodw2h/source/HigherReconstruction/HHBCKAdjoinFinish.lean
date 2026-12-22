import HigherReconstruction.HHBCKAdjoinLift

/-! §5.3: retain the specified H⁰ label on the actual h-adjoined
quotients, through the chosen first section and strict extension. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive COS
open HHBarMap HHBarMap.DGSide
open PeifferLinear PeifferBridge TwoTerm ResidueDual ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian

universe u
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

variable {k Λ Γ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Ring Γ] [Algebra k Γ]
  (W : HAdjoin.Data k Λ) (Z : HAdjoin.Data k Γ)
  [Nontrivial W.words.fragment.H0] [Nontrivial Z.words.fragment.H0]
  (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)

namespace MarkedProjection

theorem full_over
    {a : NCCR.Transfer (presentation W)} {b : NCCR.Transfer (presentation Z)}
    {p : COS.Zigzag (window W) (window Z)}
    (v : MarkedProjection W Z φ a b p) (E : COS.Envelope a.M a.m) :
    fullOver W Z φ := by
  obtain ⟨q⟩ := v.strict E
  exact Realization.over (W:=W) (Z:=Z) (φ:=φ) (a:=a) (b:=b) (E:=E) (F:=v.F) q

end MarkedProjection

namespace Modifying
variable {P : Pack k W.words.fragment.H0} {Q : Pack k Z.words.fragment.H0}
  (a : Represents W P) (b : Represents Z Q)

omit [Nontrivial W.words.fragment.H0] [Nontrivial Z.words.fragment.H0] in
theorem full_to_line (h : fullOver W Z φ) :
    (P.chart.intrinsic Q.chart φ).change.transportEquiv '' a.line = b.line := by
  apply (a.first b φ).mp
  obtain ⟨f,h₀⟩ := h
  refine ⟨f.window (-1),?_⟩
  intro z
  obtain ⟨x,rfl⟩ := ((full W).windowEquiv (by decide : (-1:ℤ) ≤ 0) le_rfl).surjective z
  rw [f.window_natural,fullH0_natural,fullH0_natural,h₀]

end Modifying
#print axioms MarkedProjection.full_over
#print axioms Modifying.full_to_line
end HigherReconstruction.PeifferBar.Adjoined
end
