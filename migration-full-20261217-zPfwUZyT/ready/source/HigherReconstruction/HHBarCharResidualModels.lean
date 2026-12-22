import HigherReconstruction.HHBarCharResidualLaw
import HigherReconstruction.HHBarCharResidualTransport
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

namespace Residual
open Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

open ExteriorCoordinates

variable {g : I → Option I}

variable {y w : J → I} {o : Option I}
variable [Fintype J] {B : Blocks T b y w}
local notation "j₀" => (fun _ : J => false)

open Characteristic.Corner

abbrev PairSpace (k : Type*) [Field k] (y w : J → I) (i : I) (n : ℤ) :=
  Base k y w (some i) n × Base k y w (some i) (n-1)

namespace Layout
section Even
variable (L : Layout B none)

def linearEven (n : ℤ) : Base k y w none n ≃ₗ[k] L.source.c.X n :=
  LinearEquiv.ofEq _ _ (even_case L n).symm

def evenModel := Transfer.algebra L.source (X := fun n => ↥(Base k y w none n)) L.linearEven

def evenIso : Iso L.evenModel L.source :=
  Transfer.iso L.source (X := fun n => ↥(Base k y w none n)) L.linearEven

theorem even_m (h : p+q=n) (x : L.evenModel.c.X p) (z : L.evenModel.c.X q) :
    (L.evenModel.m h x z).val = x.val*z.val :=
  congrArg (fun u : L.source.c.X n => u.val) (L.evenIso.mul h x z)

theorem even_d (x : L.evenModel.c.X n) :
    (L.evenModel.c.d n x).val = delta (baseD (axes y w none) (adapt (axes y w none) b)) x.val :=
  (congrArg (fun u : L.source.c.X (n+1) => u.val) (L.evenIso.d n x).symm).trans
    (L.delta_base (L.linearEven n x).property)

end Even

section Odd
variable (L : Layout B (some i)) {α : k} (h : α*α = -1)

def linearOdd (h : α*α = -1) (n : ℤ) : PairSpace k y w i n ≃ₗ[k] L.source.c.X n :=
  L.split α (square_root_ne h) n

def oddModel (L : Layout B (some i)) (h : α*α = -1) :=
  Transfer.algebra L.source (X := PairSpace k y w i) (L.linearOdd h)

def oddIso (L : Layout B (some i)) (h : α*α = -1) : Iso (L.oddModel h) L.source :=
  Transfer.iso L.source (X := PairSpace k y w i) (L.linearOdd h)

theorem odd_eval (x : (L.oddModel h).c.X n) :
    ((L.oddIso h).eq n x).val = x.1.val + x.2.val * generator α i := rfl

theorem odd_m (e : p+q=n) (x : (L.oddModel h).c.X p) (z : (L.oddModel h).c.X q) :
    let a := (L.oddModel h).m e x z
    a.1.val + a.2.val * generator α i =
      (x.1.val * z.1.val + uPow k I 1 • (x.2.val * parity z.2.val)) +
      (x.1.val * z.2.val + x.2.val * parity z.1.val) * generator α i :=
  (congrArg (fun u : L.source.c.X n => u.val) ((L.oddIso h).mul e x z)).trans
    (clifford_product (x := x.1.val) (v := x.2.val) h z.1.property z.2.property)

theorem odd_d (x : (L.oddModel h).c.X n) :
    let a := (L.oddModel h).c.d n x
    let E := axes y w (some i)
    let d := delta (baseD E (adapt E b))
    a.1.val + a.2.val * generator α i = d x.1.val + d x.2.val * generator α i :=
  (congrArg (fun u : L.source.c.X (n+1) => u.val) ((L.oddIso h).d n x).symm).trans
    (L.clifford_base_d α x.1.property x.2.property)
end Odd

#print axioms even_d
#print axioms odd_m
#print axioms odd_d
end Layout


end Residual
end Axis
end HigherReconstruction.Characteristic.K
