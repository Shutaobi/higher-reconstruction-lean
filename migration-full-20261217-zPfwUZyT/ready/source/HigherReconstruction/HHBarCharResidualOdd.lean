import HigherReconstruction.HHBarCharResidualComponents
import HigherReconstruction.HHBarCharResidualGradedD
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
open Small
namespace Layout

abbrev cells (k : Type*) [Field k] (y w : J → I) (i : I)
    (b : I → P k I) (n : ℤ) :
    Square.Row (simple b y w (some i)) n ≃ₗ[k] PairSpace k y w i n :=
  LinearEquiv.prodCongr
    (intoBody (axes y w (some i)) (simple b y w (some i)) n)
    (intoBody (axes y w (some i)) (simple b y w (some i)) (n-1))

variable [CharZero k] (L : Layout B (some i)) {α : k} (h : α*α = -1)
  (ad : Adapted T b) (hb : Splits F b)

def fromSquare : Iso (Square.algebra (simple b y w (some i))) (L.oddModel h) where
  eq := cells k y w i b
  one := by
    apply ((L.oddIso h).eq 0).injective
    rw [(L.oddIso h).one]
    apply Subtype.ext
    let f := simple b y w (some i)
    let E := axes y w (some i)
    change (intoBody E f 0 (ordinaryAlgebra f).u).val +
      (intoBody E f (0-1) 0).val * generator α i = 1
    rw [into_one,map_zero,Submodule.coe_zero,zero_mul,add_zero]
  mul {p q n} e x z := by
    have t := L.coefficients_m h e (cells k y w i b p x) (cells k y w i b q z)
    have a := into_real (axes y w (some i)) (simple b y w (some i)) e x z
    have d := into_imag (axes y w (some i)) (simple b y w (some i)) e x z
    exact Prod.ext (Subtype.ext (a.trans t.1.symm)) (Subtype.ext (d.trans t.2.symm))
  d n x := by
    have t := L.coefficients_d h (cells k y w i b n x)
    have a := into_d (axes y w (some i)) b x.1
    have d := into_d_at (axes y w (some i)) b (show n-1+1=n+1-1 by omega)
      x.2 ((Square.algebra (simple b y w (some i))).c.d n x).2 rfl
    exact Prod.ext (Subtype.ext (t.1.trans a.symm)) (Subtype.ext (t.2.trans d.symm))

def squareCorner : Morphism (RingHom.id k) (Square.algebra (simple b y w (some i)))
    (B.ordinaryP ad j₀).algebra :=
  Arrows.thenMap (L.fromSquare h).arrow (L.oddArrow h ad)

theorem squareCorner_value (x : Square.Row (simple b y w (some i)) n) :
    ((L.squareCorner h ad).f.app n x).val.val =
      B.project j₀ * ((cells k y w i b n x).1.val +
        (cells k y w i b n x).2.val * generator α i) * B.project j₀ :=
  L.odd_value h ad ((L.fromSquare h).eq n x)

theorem squareCorner_quasi : Quasi (L.squareCorner h ad).f :=
  Arrows.compose _ _ (L.fromSquare h).quasi (L.odd_quasi h ad)

def squarePrimitive : Morphism (RingHom.id k) (Square.algebra (simple b y w (some i)))
    (Upper.Endk (algebraMap k (DiagonalPowerBoxes.R k I)) (B.primitive hb)) :=
  Arrows.thenMap (L.fromSquare h).arrow (Arrows.thenMap (L.oddIso h).arrow (L.toPrimitive ad hb))

theorem squarePrimitive_quasi : Quasi (L.squarePrimitive h ad hb).f :=
  Arrows.compose _ _ (L.fromSquare h).quasi (L.odd_primitive h ad hb)

#print axioms fromSquare
#print axioms squareCorner_value
#print axioms squareCorner_quasi
#print axioms squarePrimitive_quasi
end Layout


end Residual
end Axis
end HigherReconstruction.Characteristic.K
