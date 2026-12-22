import HigherReconstruction.NQPeriod

/-!
# §4.1 on a dg Morita equivalence, not a quasi-isomorphism of Q's

Take the given enhanced perfect equivalence. Its universal quotient
and Karoubi models need not identify regular objects. Restrict the
localized perfect equivalence by its intrinsic finite test, then pass
to the actual closed-point enhancements on the two sides.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Periodic.Cat Periodic.Cat.DG
set_option maxRecDepth 15000
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 225000
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]

open Characteristic.K.HExt.Polar
attribute [local instance] Original.add Original.mod Original.finite
  Common.add Common.mod Common.finite

namespace Original
variable {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (a : Original E M K m)

open PrimeGrowth.Hypersurface
universe z
variable {J S N : Type} [CommRing S] [Algebra k S] [IsLocalRing S]
  [AddCommGroup N] [Module S N] [Module k N] [IsScalarTower k S N] [Module.Finite S N]
  [Fintype J] [DecidableEq J] {F : Equation k J S} (b : Original F N K m)
  (n : ¬Module.Free R M) (n' : ¬Module.Free S N)

variable {h l : Type} {L : Type z} [Field h] [CharZero h] [Uncountable h]
  [Field l] [CharZero l] [Field L] [LinearOrder L]
  (d : Split.Direct.Data E F m a.original.singular h l L)

include n n' in
theorem recover_supported (p : Cat.Path (K.perf (full ((C R M).data k))) (K.perf (full ((C S N).data k))))
    (u : p.Models (K.model (full ((C R M).data k))) (K.model (full ((C S N).data k)))) :
    Nonempty (Cat.Path (Cat.closedWorld a.sg a.point) (Cat.closedWorld b.sg b.point)) := by
  obtain ⟨q⟩ := p.localize_finite _ _ u
  obtain ⟨x⟩ := a.derived_cut n
  obtain ⟨y⟩ := b.derived_cut n'
  exact ⟨(x.symm.comp q).comp y⟩

include n n' d in
theorem reconstruct (p : Cat.Path (K.perf (full ((C R M).data k))) (K.perf (full ((C S N).data k))))
    (u : p.Models (K.model (full ((C R M).data k))) (K.model (full ((C S N).data k)))) :
    Nonempty (Cat.Path (Cat.closedWorld a.sg a.point) (Cat.closedWorld b.sg b.point)) ∧
    E.OriginalProfile F m ∧ E.MinimalContact F m ∧
      (∀ j : ℕ, Dimension R j → Dimension S j →
        Fintype.card I = Fintype.card J ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S)) := by
  obtain ⟨q⟩ := a.recover_supported b n n' p u
  have z := E.via_closed F m a.common.marked b.common.marked
    (Split.Direct.laws a.common.marked d) q
  exact ⟨⟨q⟩,z.1,z.2.1,z.2.2.1⟩

end Original
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.recover_supported
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.reconstruct
