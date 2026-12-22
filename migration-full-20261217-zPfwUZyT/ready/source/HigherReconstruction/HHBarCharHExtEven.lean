import HigherReconstruction.HHBarCharHExtPiece
import HigherReconstruction.HHBarCharHExtRead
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

namespace Deep
variable (d : Deep b)
include d

theorem actual (x : H (ordinaryK b) n) :
    ∃ z : piece k I n, reg k I z.val = d.readH n x := by
  obtain ⟨x,rfl⟩ := (exacts (ordinaryK b) n).mkQ_surjective x
  have hw := small_wt x.val.property
  have ed : delta (D b) x.val.val = 0 := congrArg Subtype.val
    (show (ordinaryK b).d n x.val = 0 from x.property)
  obtain ⟨z,hz⟩ := (d.lifts hw (d.commutes ed)).1
  refine ⟨⟨z,?_⟩,hz⟩
  change wt n (represent (Periodic k) I z)
  rwa [hz]

def evenMap (n : ℤ) : H (ordinaryK b) n →ₗ[k] piece k I n where
  toFun x := (d.actual x).choose
  map_add' x y := by
    apply Subtype.ext
    apply faithful
    change reg k I (d.actual (x+y)).choose.val =
      reg k I ((d.actual x).choose.val + (d.actual y).choose.val)
    rw [(d.actual _).choose_spec,map_add (reg k I),(d.actual x).choose_spec,
      (d.actual y).choose_spec,map_add]
  map_smul' a x := by
    apply Subtype.ext
    apply faithful
    change reg k I (d.actual (a • x)).choose.val = reg k I (a • (d.actual x).choose.val)
    rw [(d.actual _).choose_spec,reg_smul,(d.actual x).choose_spec,d.read_smul]

theorem evenMap_spec (x : H (ordinaryK b) n) :
    reg k I (d.evenMap n x).val = d.readH n x := (d.actual x).choose_spec

theorem evenMap_bij (n : ℤ) : Function.Bijective (d.evenMap n) := by
  constructor
  · intro x y e
    apply d.read_inj
    rw [← d.evenMap_spec,← d.evenMap_spec,e]
  · intro z
    obtain ⟨f,hf,df,ef⟩ := (d.lifts z.property (image_commutes z.val)).2
    let x : cycles (ordinaryK b) n := ⟨⟨f,hf⟩,Subtype.ext df⟩
    refine ⟨cls (ordinaryK b) n x,Subtype.ext (faithful ?_)⟩
    change reg k I (d.evenMap n _).val = reg k I z.val
    rw [d.evenMap_spec,d.read_cls]
    exact ef

/-- All integers at once, with the original product and original unit. -/
def even (n : ℤ) : H (ordinaryK b) n ≃ₗ[k] piece k I n :=
  LinearEquiv.ofBijective _ (d.evenMap_bij n)

theorem even_spec (x : H (ordinaryK b) n) :
    reg k I (d.even n x).val = d.readH n x := d.evenMap_spec x

theorem even_mul (x : H (ordinaryK b) p) (y : H (ordinaryK b) q) :
    (d.even (p+q) ((ordinaryAlgebra b).classMul (p:=p) (q:=q) x y)).val =
    (d.even p x).val * (d.even q y).val := by
  apply show Function.Injective (reg k I) from faithful
  rw [d.even_spec,map_mul,d.even_spec,d.even_spec,d.read_mul]

theorem even_one :
    (d.even 0 (cls (ordinaryK b) 0 ⟨unitB b,ordinary_d_unit b⟩)).val = 1 := by
  apply show Function.Injective (reg k I) from faithful
  rw [d.even_spec,d.read_one,map_one]

#print axioms even
#print axioms even_mul
#print axioms even_one
end Deep
end HExt
end HigherReconstruction.Characteristic.K
