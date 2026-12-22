import HigherReconstruction.MXRep

/-! Use the literal ordinary form of the Takahashi support order for
two cokernels of finite matrix factorizations, then transport through
the actual chosen isomorphisms in the original enhanced category. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar
open Periodic FiniteQuotient
set_option maxRecDepth 14500
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [DecidableEq I] [Fintype I] {E : Equation k I R}
  {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ)

def SupportOrder (E : Equation k I R) (Y : Cat.World.{0,1} k)
    (Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O) : Prop :=
  ∀ U V : (BRTV.free E.F).Obj,
    Y.G.thickOf (Γ (((BRTV.Fibre.ofEquiv E.coords).cokernel U).M))
      (Γ (((BRTV.Fibre.ofEquiv E.coords).cokernel V).M)) ↔
    Support.nonfree R ((BRTV.Fibre.ofEquiv E.coords).cokernel V).M ⊆
      Support.nonfree R ((BRTV.Fibre.ofEquiv E.coords).cokernel U).M

theorem on_iso {x y a b : Y.O} (u : Y.G.Iso x a 0) (v : Y.G.Iso y b 0) :
    Y.G.thickOf x y ↔ Y.G.thickOf a b := by
  constructor
  · intro h P t ha
    have hx := t.split u.grade u.cog u.left ha
    exact t.split v.back0.grade v.back0.cog v.back0.left (h P t hx)
  · intro h P t hx
    have ha := t.split u.back0.grade u.back0.cog u.back0.left hx
    exact t.split v.grade v.cog v.left (h P t ha)

theorem assigned_order (t : SupportOrder E Y Γ) : p.rep.Takahashi Y.G := by
  intro x y
  exact (on_iso (Y:=Y) (p.assigned x) (p.assigned y)).trans (t (p.probe x) (p.probe y))

end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.SupportOrder
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.on_iso
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.assigned_order
