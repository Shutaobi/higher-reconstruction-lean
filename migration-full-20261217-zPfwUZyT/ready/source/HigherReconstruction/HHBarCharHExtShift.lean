import HigherReconstruction.HHBarCharHExtRows
import HigherReconstruction.HHBarCharHExtEven
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

open Axis.Residual
namespace Rows

def split (b : I → P k I) (n : ℤ) :
    H (Square.complex b) n →ₗ[k] H (ordinaryK b) n × H (ordinaryK b) (n-1) where
  toFun := Quotient.lift both (fun x y h => (same x y).mp (Quotient.sound h))
  map_add' x y := by
    induction x using Quotient.inductionOn with | _ x =>
    induction y using Quotient.inductionOn with | _ y =>
    exact Prod.ext (map_add (cls (ordinaryK b) n) (real x) (real y))
      (map_add (cls (ordinaryK b) (n-1)) (imag x) (imag y))
  map_smul' a x := by
    induction x using Quotient.inductionOn with | _ x =>
    exact Prod.ext (map_smul (cls (ordinaryK b) n) a (real x))
      (map_smul (cls (ordinaryK b) (n-1)) a (imag x))

theorem split_bij (b : I → P k I) (n : ℤ) : Function.Bijective (split b n) := by
  constructor
  · intro x y
    obtain ⟨x,rfl⟩ := (exacts (Square.complex b) n).mkQ_surjective x
    obtain ⟨y,rfl⟩ := (exacts (Square.complex b) n).mkQ_surjective y
    exact (same x y).mpr
  · rintro ⟨x,y⟩
    obtain ⟨x,rfl⟩ := (exacts (ordinaryK b) n).mkQ_surjective x
    obtain ⟨y,rfl⟩ := (exacts (ordinaryK b) (n-1)).mkQ_surjective y
    exact ⟨cls (Square.complex b) n (join x y),rfl⟩

def equiv (b : I → P k I) (n : ℤ) :
    H (Square.complex b) n ≃ₗ[k] H (ordinaryK b) n × H (ordinaryK b) (n-1) :=
  LinearEquiv.ofBijective _ (split_bij b n)

#print axioms equiv
end Rows

abbrev oddPiece (k I : Type*) [Field k] [Fintype I] (n : ℤ) :=
  piece k I n × piece k I (n-1)

namespace Deep
variable (d : Deep b)
include d

def odd (n : ℤ) : H (Square.complex b) n ≃ₗ[k] oddPiece k I n :=
  (Rows.equiv b n).trans ((d.even n).prodCongr (d.even (n-1)))

theorem odd_fst (x : Rows.Z b n) :
    reg k I (d.odd n (cls (Square.complex b) n x)).1.val = small k I x.val.1.val :=
  d.even_spec (cls (ordinaryK b) n (Rows.real x))

theorem odd_snd (x : Rows.Z b n) :
    reg k I (d.odd n (cls (Square.complex b) n x)).2.val = small k I x.val.2.val :=
  d.even_spec (cls (ordinaryK b) (n-1) (Rows.imag x))

#print axioms odd
#print axioms odd_fst
end Deep
end HExt
end HigherReconstruction.Characteristic.K
