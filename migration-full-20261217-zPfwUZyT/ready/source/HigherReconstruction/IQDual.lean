import HigherReconstruction.D5GeoKernelDuality
import HigherReconstruction.PeifferOmegaEnd
import HigherReconstruction.PeifferFiniteOmega

/-!
# The bimodule comparison on full H⁻¹; no unit section or nonzero assumption is built in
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



structure Represents where
  e : COS.H (full W) (-1) ≃ₗ[k] Omega k P.R
  left : ∀ a x, e (multiply ((fullH0 W).symm a) x rfl) = P.chart.actions.left a (e x)
  right : ∀ x a, e (multiply x ((fullH0 W).symm a) rfl) = P.chart.actions.right (e x) a

namespace Represents

def fromBalanced [Nontrivial W.words.fragment.H0]
    {C : ResidueDual.Chart k P.R} {s : (balanced W).Choice}
    (d : ResidueDual.Chart.Duality P.chart C (Kernel.actions s)) : Represents W P where
  e := (BarRead.negative W).symm.trans d.omega
  left := by
    intro a x
    obtain ⟨y,rfl⟩ := (BarRead.negative W).surjective x
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,← BarRead.left W s,
      LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,d.left]
  right := by
    intro x a
    obtain ⟨y,rfl⟩ := (BarRead.negative W).surjective x
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,← BarRead.right W s,
      LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,d.right]

theorem endomorphisms :
    Nonempty (bimoduleEnd P.chart.actions ≃ₐ[k] Subalgebra.center k P.R) :=
  ⟨P.chart.endIso⟩

variable {W P} (p q : Represents W P)

theorem scalar :
    ∃ c : Subring.center P.R, ∀ x, q.e x = c • p.e x := by
  let f := (p.e.symm.trans q.e).toLinearMap.toAddMonoidHom
  have l (a : W.words.fragment.H0) (y : Omega k P.R) :
      f (P.chart.actions.left a y) = P.chart.actions.left a (f y) := by
    obtain ⟨x,rfl⟩ := p.e.surjective y
    change q.e (p.e.symm (P.chart.actions.left a (p.e x))) =
      P.chart.actions.left a (q.e (p.e.symm (p.e x)))
    rw [← p.left,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,q.left]
  have r (y : Omega k P.R) (a : W.words.fragment.H0) :
      f (P.chart.actions.right y a) = P.chart.actions.right (f y) a := by
    obtain ⟨x,rfl⟩ := p.e.surjective y
    change q.e (p.e.symm (P.chart.actions.right (p.e x) a)) =
      P.chart.actions.right (q.e (p.e.symm (p.e x))) a
    rw [← p.right,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,q.right]
  obtain ⟨c,h,_⟩ := P.chart.dualFrame.unique_scalar f l r
  refine ⟨c,fun x => ?_⟩
  have v : q.e (p.e.symm (p.e x)) = c • p.e x := h _
  rwa [LinearEquiv.symm_apply_apply] at v

theorem unit :
    ∃! u : (Subring.center P.R)ˣ, ∀ x, q.e x = (u : Subring.center P.R) • p.e x := by
  obtain ⟨c,h⟩ := p.scalar q
  obtain ⟨d,g⟩ := q.scalar p
  have e : c*d = 1 := by
    apply P.chart.dualFrame.faithful
    intro y
    obtain ⟨x,rfl⟩ := q.e.surjective y
    rw [mul_smul,← g,← h,one_smul]
  refine ⟨⟨c,d,e,(mul_comm d c).trans e⟩,h,?_⟩
  intro v hv
  apply Units.ext
  apply P.chart.dualFrame.faithful
  intro y
  obtain ⟨x,rfl⟩ := p.e.surjective y
  exact (hv x).symm.trans (h x)

#print axioms fromBalanced
#print axioms endomorphisms
#print axioms scalar
#print axioms unit
end Represents

end HigherReconstruction.PeifferBar.Adjoined.Modifying

