import HigherReconstruction.NQMorita
import HigherReconstruction.MZSelected

/-!
# Prop. cat:quotient: exact internal use of Booth 6.4.6

Use the free column Λe itself, right-e cut of End_R(R⊕M),
then the nonpositive assertion *for that composite*. No separately
chosen stable-Hom module, residue representative, periodicity class,
cone equivalence or dg algebra localization is supplied.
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

open PrimeGrowth.Hypersurface
open Characteristic.K.HExt.Polar
attribute [local instance] Original.add Original.mod Original.finite

namespace BoothSite
variable {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (a : BoothSite E M K m)

def Nonpositive (d : ℕ) : Prop :=
  Dimension R d → Depth.AtLeast R M d →
    ∀ i : ℤ, i ≤ 0 →
      Function.Bijective ((a.src.f.thenMap (a.arrow.endMap a.Q)).onH i)

def supply {d : ℕ} (b : a.Nonpositive d) (dim : Dimension R d)
    (depth : Depth.AtLeast R M d) (order : Models.SupportOrder E a.sg a.Γ) : Original E M K m :=
  a.realize (b dim depth) order

variable {d : ℕ} (b : a.Nonpositive d) (dim : Dimension R d)
    (depth : Depth.AtLeast R M d) (t : Models.SupportOrder E a.sg a.Γ)

theorem column_mark : (a.supply b dim depth t).e = FreeComponent.evaluation R M := rfl

theorem exact_map : (a.supply b dim depth t).component.booth.xi =
    a.src.f.thenMap (a.arrow.endMap a.Q) := rfl

theorem representative (y : a.sg.O) :
    (a.supply b dim depth t).rep.T y = (a.original.literal y).M := rfl

end BoothSite
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite.Nonpositive
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite.supply
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite.column_mark
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite.exact_map
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite.representative
