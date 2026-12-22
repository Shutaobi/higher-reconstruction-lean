import HigherReconstruction.NQTakahashi
import HigherReconstruction.KEBack
import HigherReconstruction.MZSelected

/-!
# Transport the support order through the actual module functor

Only Buchweitz's fully faithful graded stable-CM realization, with
its own source triangles, is a comparison premise. Density follows
here from the very same finite matrix factorization used to compute
stable endomorphisms; no replacement of the original world occurs.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar
open Periodic FiniteQuotient.Recognition.Periodic OneCurve.Four
set_option maxRecDepth 9800
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
variable {R k : Type} [CommRing R] [IsLocalRing R] [Field k] [Algebra k R]

structure Buchweitz (Y : Cat.World.{0,1} k)
    (Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O) where
  C : Cat.{0} (CM R)
  cones : C.Cones
  map : Cat.Functor C Y.G (fun W => Γ W.val.M)
  full : map.FullyFaithful

namespace Buchweitz
variable {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (b : Buchweitz Y Γ) {I : Type} [Fintype I] [DecidableEq I]
  {E : Equation k I R} (p : Models E Y Γ) (base : Depth.AtLeast R R 3)

include p base in
theorem realizes : b.map.Equivalence := by
  refine ⟨b.full,fun y => ?_⟩
  obtain ⟨V,⟨a⟩⟩ := p.actual_cover y
  let W : CM R := ⟨(BRTV.Fibre.ofEquiv E.coords).cokernel V,Models.original_cm E base V⟩
  exact ⟨W,⟨a.back0⟩⟩

include p base in
theorem reflects (fill : Y.G.Fill) (U V : CM R) :
    Y.G.thickOf (Γ U.val.M) (Γ V.val.M) ↔ b.C.thickOf U V := by
  constructor
  · intro h P closed hu
    have e := b.realizes p base
    obtain ⟨A,ha,⟨a⟩⟩ := h _ (e.transport_thick b.cones fill closed)
      ⟨U,hu,⟨Cat.Iso.refl Y.G _⟩⟩
    exact b.full.split closed ha a.back0.grade a.back0.cog a.back0.left
  · intro g P closed hu
    exact g _ (b.map.preimage closed) hu

include p base in
theorem classification [IsNoetherianRing R] [IsDomain R]
    (fill : Y.G.Fill) (t : Theorem66 b.C) :
    Models.Classification E Y Γ := by
  intro U V hu hv
  let X : CM R := ⟨(BRTV.Fibre.ofEquiv E.coords).cokernel U,hu⟩
  let Z : CM R := ⟨(BRTV.Fibre.ofEquiv E.coords).cokernel V,hv⟩
  exact (b.reflects p base fill X Z).trans (t.two X Z)

end Buchweitz
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak
end
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Selected
open D5Contact.Formal.Geometry ResidueDual.Node.Chart Periodic
set_option maxRecDepth 15000
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 250000
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R] [IsDomain R] [IsNoetherianRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (a : Selected E M K m) (A : Order k R M)
  (b : Tak.Buchweitz a.sg a.Γ) (t : Tak.Theorem66 b.C)

def recognized : Original E M K m :=
  a.named A (b.classification a.original A.base_depth a.fill t)

theorem same_probe (y : a.sg.O) :
    (a.recognized A b t).rep.T y = (a.original.literal y).M := rfl

theorem same_embedding :
    (a.recognized A b t).common.marked.original.identify =
      PointRecovery.Morita.Route.forward a.original.inclusion := rfl

end HigherReconstruction.PeifferBar.Adjoined.Modifying.Selected
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.Buchweitz
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.Buchweitz.realizes
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.Buchweitz.reflects
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.Buchweitz.classification
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Selected.recognized
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Selected.same_probe
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Selected.same_embedding
