import HigherReconstruction.NQBooth
import HigherReconstruction.DiagonalSelectedTwPrinted
import HigherReconstruction.DiagonalSelectedTwAllCM

/-! Prop. cat:quotient with the original MCM and dimension inputs. -/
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

namespace BoothSite
variable {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (a : BoothSite E M K m)


open PrimeGrowth.Hypersurface
universe z

def order_cm {d : ℕ} (base : Depth.AtLeast R R d)
    (u : AllCM.Buchweitz a.sg a.Γ d) (t : AllCM.Classification u.C) :
    Models.SupportOrder E a.sg a.Γ := by
  letI : IsNoetherianRing R := (BRTV.Fibre.ofEquiv E.coords).noetherian
  exact Models.on_probes E a.sg a.Γ base (u.classified a.original base a.fill t)

variable {J S N : Type} [CommRing S] [Algebra k S] [IsLocalRing S]
  [AddCommGroup N] [Module S N] [Module k N] [IsScalarTower k S N] [Module.Finite S N]
  [Fintype J] [DecidableEq J] {F : Equation k J S} (b : BoothSite F N K m)
  (n : ¬Module.Free R M) (n' : ¬Module.Free S N)

variable {h l : Type} {L : Type z} [Field h] [CharZero h] [Uncountable h]
  [Field l] [CharZero l] [Field L] [LinearOrder L]
  (d : Split.Direct.Data E F m a.original.singular h l L)

variable {i j : ℕ} (x : Dimension R i) (y : Dimension S j)
  (r : Depth.AtLeast R R i) (s : Depth.AtLeast S S j)
  (u : AllCM.Buchweitz a.sg a.Γ i) (v : AllCM.Buchweitz b.sg b.Γ j)
  (t : AllCM.Classification u.C) (w : AllCM.Classification v.C)
  (hM : Depth.AtLeast R M i) (hN : Depth.AtLeast S N j)
  (ba : a.Nonpositive i) (bb : b.Nonpositive j)

include n n' d x y r s t w hM hN ba bb in
theorem quotient (p : Cat.Path (K.perf (full ((C R M).data k))) (K.perf (full ((C S N).data k))))
    (loc : p.Models (K.model (full ((C R M).data k))) (K.model (full ((C S N).data k)))) :
    Nonempty (Cat.Path (Cat.closedWorld a.sg (a.Γ (R ⧸ maximalIdeal R)))
      (Cat.closedWorld b.sg (b.Γ (S ⧸ maximalIdeal S)))) ∧
    E.OriginalProfile F m ∧ E.MinimalContact F m ∧ E.AtDimensions F i j ∧
    (i = j → Fintype.card I = Fintype.card J ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S)) := by
  let A := a.supply ba x hM (a.order_cm r u t)
  let B := b.supply bb y hN (b.order_cm s v w)
  have z := A.reconstruct B n n' d p loc
  have bound := (E.at_dimensions F x y).mp (E.lower F m z.2.2.1)
  exact ⟨z.1,z.2.1,z.2.2.1,bound,fun e => z.2.2.2 i x (e.symm ▸ y)⟩

end BoothSite
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite.order_cm
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite.quotient
