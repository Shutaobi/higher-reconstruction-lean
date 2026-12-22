import HigherReconstruction.HHBarCharMatrixExact
import HigherReconstruction.HHBarCharStrictSection

/-!
The actual point target of the characteristic map: a linear equivalence
on literal kernel/image quotients, not a choice of cohomology coordinates.
-/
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

open BarTriangular BarCoderivation BarDesuspension HHBarMap
namespace MatrixBar

open AlgebraBar
variable [CharZero k] (ad : Adapted T b)

theorem point_onto (x : DiagonalClasses.cycles (ordinaryK b) (p+1)) :
    ∃ y : (source ad).bar.pointCycles p,
      DiagonalClasses.cls (ordinaryK b) (p+1) (pointCycle ad y) =
      DiagonalClasses.cls (ordinaryK b) (p+1) x := by
  have hx : delta (D b) x.val.val = 0 := congrArg Subtype.val x.property
  obtain ⟨u,hu,q⟩ := (zero_twist ad).normal 0 0 _ x.val.property
    (by rw [zero_df,hx]; exact (good k T _).zero_mem)
  rw [zero_df] at q
  rw [add_sub_cancel_right] at hu
  let y : space k T (p+1) := ⟨_,q⟩
  have e : realize k T (letter (encode y)) = x.val.val - delta (D b) u :=
    (realize_letter _).trans (read_encode _)
  have closed : (source ad).bar.b (letter (encode y)) = 0 :=
    (prim_closed ad (prim_encode y)).mpr (by rw [e,map_sub,hx,D_eq,delta_sq,sub_zero])
  refine ⟨⟨_,prim_encode y,closed⟩,?_⟩
  symm
  rw [DiagonalClasses.cls_eq,DiagonalEnriched.boundary_at]
  refine ⟨⟨u,hu⟩,Subtype.ext ?_⟩
  change delta (D b) u = x.val.val - realize k T (letter (encode y))
  rw [e,sub_sub_cancel]

def pointLinear (p : ℤ) :
    (source ad).bar.H p →ₗ[k] DiagonalClasses.H (ordinaryK b) (p+1) where
  toFun := Quotient.lift (fun x => DiagonalClasses.cls (ordinaryK b) (p+1) (pointCycle ad x))
    (fun x y h => (point_faithful ad x y).mp (Quotient.sound h))
  map_add' x y := by
    induction x using Quotient.inductionOn with | _ x =>
    induction y using Quotient.inductionOn with | _ y =>
    change DiagonalClasses.cls (ordinaryK b) (p+1) (pointCycle ad (x+y)) =
      DiagonalClasses.cls (ordinaryK b) (p+1) (pointCycle ad x) + DiagonalClasses.cls (ordinaryK b) (p+1) (pointCycle ad y)
    rw [← map_add]
    apply congrArg
    apply Subtype.ext
    exact Subtype.ext (map_add (realize k T) x.val y.val)
  map_smul' c x := by
    induction x using Quotient.inductionOn with | _ x =>
    change DiagonalClasses.cls (ordinaryK b) (p+1) (pointCycle ad (c • x)) =
      c • DiagonalClasses.cls (ordinaryK b) (p+1) (pointCycle ad x)
    rw [← map_smul]
    apply congrArg
    apply Subtype.ext
    exact Subtype.ext (map_smul (realize k T) c x.val)

def pointIso (p : ℤ) :
    (source ad).bar.H p ≃ₗ[k] DiagonalClasses.H (ordinaryK b) (p+1) :=
  LinearEquiv.ofBijective (pointLinear ad p) (by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
      exact (point_faithful ad x y).mpr
    · intro z
      obtain ⟨x,rfl⟩ := (DiagonalClasses.exacts _ _).mkQ_surjective z
      obtain ⟨y,h⟩ := point_onto ad x
      exact ⟨(source ad).bar.point p y,h⟩)

theorem pointIso_cls (x : (source ad).bar.cycles p) :
    pointIso ad p ((source ad).bar.chi p ((source ad).bar.cls p x)) =
      DiagonalClasses.cls (ordinaryK b) (p+1) (pointCycle ad ((source ad).bar.empty p x)) := rfl

#print axioms pointIso
#print axioms pointIso_cls
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
