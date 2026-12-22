import HigherReconstruction.DiagonalSelectedTwLiteralEntry
import HigherReconstruction.DiagonalSelectedTwRescaleEntry
import HigherReconstruction.DiagonalSelectedTwOriginal

/-! The actual original formal Morse change at the fixed quotient.
For the subsequent polar normalization, lift precisely the chosen
source presentation over the same R; this does not select an
unrelated algebraically isomorphic quotient. The resulting explicit
route is available, but not silently substituted for the externally
supplied Normalization.comparison. -/
noncomputable section

namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open MvPowerSeries
open Characteristic.K.HExt.Polar BRTV
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [Fintype I] [DecidableEq I] (E : Equation k I R) (m : Morse k)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

/-- The actual E.move of the given formal right equivalence, with
unit 1, over exactly the actual E.chart. -/
def actualMorseFibreLift31 :
    Ambient.Lift (Fibre.ofEquiv E.coords) (Fibre.ofEquiv (E.chart m)) where
  α := E.move m
  u := 1
  commute x := by
    apply (E.chart m).injective
    rw [Fibre.commute (E.chart m) (E.move m x)]
    unfold chart
    rw [AlgEquiv.trans_apply, Fibre.commute E.coords x]
  square := by
    change ((↑(1 : (P k I)ˣ) : P k I)^2) * (E.move m) E.F = (E.split m).potential
    simpa only [Units.val_one,one_pow,one_mul] using E.moved m

variable [CharZero k]

/-- Use the literal original E.coords and literal terminal
`Source.presentation`; `commute` is part of the checked lift. -/
def actualNormalizedFibreLift31 (roots : HHPrimitive.Block.RootCondition k) :
    Ambient.Lift (Fibre.ofEquiv E.coords) (BRTV.Source.presentation (E.split m) (E.chart m)) :=
  (Ambient.make (Fibre.ofEquiv E.coords) (BRTV.Source.presentation (E.split m) (E.chart m))
    roots E.sing (E.split m).normalized.chart.h ((E.split m).preserves_nonzero (E.split_nz m))).some

#print axioms actualMorseFibreLift31
#print axioms actualNormalizedFibreLift31
end HigherReconstruction.ResidueDual.Node.Chart.Equation

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV
open Periodic
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [Fintype I] [DecidableEq I] [CharZero k] [IsLocalRing R]
  {E : Equation k I R} {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ) (m : Morse k) (roots : HHPrimitive.Block.RootCondition k)

/-- A genuine transported candidate, using the original chosen p route.
No equality with any pre-existing t.comparison is asserted. -/
def actualNormalizedTransportOrlov31 :
    Orlov (BRTV.Source.presentation (E.split m) (E.chart m)) p.singular
      (ordinary (E.split m).normalized.potential) :=
  (E.actualNormalizedFibreLift31 m roots).adjusted p.ordinary_orlov E.nz

theorem actualNormalizedTransportOrlov31_forward (w : Affine (E.split m).normalized.potential) :
    (p.actualNormalizedTransportOrlov31 m roots).forward w =
      (p.ordinary_orlov.forward (affine E.nz)).trans (E.actualNormalizedFibreLift31 m roots).route := rfl

theorem actualNormalizedTransportOrlov31_entry :
    (p.actualNormalizedTransportOrlov31 m roots).Entry :=
  (E.actualNormalizedFibreLift31 m roots).normalized p.ordinary_orlov E.nz p.ordinary_entry

#print axioms actualNormalizedTransportOrlov31
#print axioms actualNormalizedTransportOrlov31_forward
#print axioms actualNormalizedTransportOrlov31_entry
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
