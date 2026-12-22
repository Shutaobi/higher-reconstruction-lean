import HigherReconstruction.HHBarCharResidualGradedD
import HigherReconstruction.HHBarCharHExtJet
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

open DiagonalEnriched
open Axis.Residual

namespace Rows
abbrev Z (b : I → P k I) (n : ℤ) := cycles (Square.complex b) n

def real (x : Z b n) : cycles (ordinaryK b) n :=
  ⟨x.val.1,congrArg Prod.fst (show (Square.complex b).d n x.val = 0 from x.property)⟩

def imag (x : Z b n) : cycles (ordinaryK b) (n-1) :=
  ⟨x.val.2,Subtype.ext (congrArg (fun z : Square.Row b (n+1) => z.2.val)
    (show (Square.complex b).d n x.val = 0 from x.property))⟩

def join (x : cycles (ordinaryK b) n) (y : cycles (ordinaryK b) (n-1)) :
    Z b n := by
  have v := congrArg (fun s : (ordinaryK b).X (n-1+1) => s.val)
       (show (ordinaryK b).d (n-1) y.val = 0 from y.property)
  change delta (D b) y.val.val = 0 at v
  refine ⟨(x.val,y.val),Prod.ext x.property (Subtype.ext ?_)⟩
  exact v

/-- Index arithmetic is performed in ℤ before applying the boundary criterion. -/
theorem raw (x y : cycles (ordinaryK b) n) :
    cls (ordinaryK b) n x = cls (ordinaryK b) n y ↔
    ∃ z : ordinary k I, wt (n-1) z ∧ delta (D b) z = x.val.val-y.val.val := by
  obtain ⟨m,rfl⟩ : ∃ m:ℤ,n=m+1 := ⟨n-1,by omega⟩
  rw [cls_eq,boundary_at,add_sub_cancel_right]
  constructor
  · rintro ⟨z,e⟩;exact ⟨z.val,z.property,congrArg Subtype.val e⟩
  · rintro ⟨z,hw,e⟩;exact ⟨⟨z,hw⟩,Subtype.ext e⟩

def both (x : Z b n) : H (ordinaryK b) n × H (ordinaryK b) (n-1) :=
  (cls (ordinaryK b) n (real x),cls (ordinaryK b) (n-1) (imag x))

theorem same (x y : Z b n) :
    cls (Square.complex b) n x = cls (Square.complex b) n y ↔ both x = both y := by
  obtain ⟨m,rfl⟩ : ∃ m:ℤ,n=m+1 := ⟨n-1,by omega⟩
  rw [cls_eq,boundary_at,both,both,Prod.mk.injEq,raw,raw]
  constructor
  · rintro ⟨z,e⟩
    exact ⟨⟨z.1.val,by rw [add_sub_cancel_right];exact z.1.property,congrArg (fun r : Square.Row b (m+1) => r.1.val) e⟩,
      ⟨z.2.val,by rw [add_sub_cancel_right];exact z.2.property,congrArg (fun r : Square.Row b (m+1) => r.2.val) e⟩⟩
  · rintro ⟨⟨s,ws,es⟩,⟨t,wt,et⟩⟩
    rw [add_sub_cancel_right] at ws wt
    exact ⟨(⟨s,ws⟩,⟨t,wt⟩),Prod.ext (Subtype.ext es) (Subtype.ext et)⟩

#print axioms same
end Rows
end HExt
end HigherReconstruction.Characteristic.K
