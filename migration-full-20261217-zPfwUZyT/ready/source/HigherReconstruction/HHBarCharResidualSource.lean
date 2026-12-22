import HigherReconstruction.HHBarCharResidualDGA
import HigherReconstruction.HHBarCharResidualUnits
import HigherReconstruction.HHBarCharDGCornerComp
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

/-- Residual source in the original matrix representation. Only
the unmarked ground field is a base ring for this dg algebra. -/
def part (k : Type*) [Field k] (y w : J → I) (o : Option I) (n : ℤ) :
    Submodule k (ordinary k I) where
  carrier := {x | x ∈ thin k y w o n ∧ FixedAll y w x}
  zero_mem' := ⟨(thin k y w o n).zero_mem,fun _ => ⟨map_zero _,map_zero _⟩⟩
  add_mem' := by
    rintro x z ⟨h,e⟩ ⟨l,r⟩
    refine ⟨(thin k y w o n).add_mem h l,fun j => ?_⟩
    exact ⟨by rw [map_add,(e j).1,(r j).1,zero_add],by rw [map_add,(e j).2,(r j).2,zero_add]⟩
  smul_mem' := by
    rintro a x ⟨h,e⟩
    refine ⟨(space k (dual y w o) (axes y w o) n).smul_mem a h,fun j => ?_⟩
    rw [coeff_smul]
    exact ⟨by rw [map_smul,(e j).1,smul_zero],by rw [map_smul,(e j).2,smul_zero]⟩

theorem part_mul {z : ordinary k I} (hx : x ∈ part k y w o n) (hz : z ∈ part k y w o q) :
    x*z ∈ part k y w o (n+q) :=
  ⟨clean_mul hx.1 hz.1,fun i =>
    ⟨Car.common_mul (hx.2 i).1 (hz.2 i).1,Car.common_mul (hx.2 i).2 (hz.2 i).2⟩⟩

theorem part_one (k : Type*) [Field k] (y w : J → I) (o : Option I) :
    (1 : ordinary k I) ∈ part k y w o 0 := by
  refine ⟨clean_one _ _,fun i => ?_⟩
  constructor <;> rw [delta_apply,map_one,one_mul,mul_one,sub_self]

namespace Layout
variable (L : Layout B o)

include L in
theorem part_d (hx : x ∈ part k y w o n) : delta (D b) x ∈ part k y w o (n+1) := by
  refine ⟨L.polarized.preserves hx.1,fun i => ?_⟩
  have A := Hyper.pair k (B.apart i i)
  have a := Car.lower_closed (D_odd b) A.cOdd (closed12 (B.col i))
  have c := Car.lower_closed (D_odd b) A.aOdd (closed21 (B.zero i))
  exact ⟨Car.common_delta A.cOdd (D_odd b) a (hx.2 i).1,
    Car.common_delta A.aOdd (D_odd b) c (hx.2 i).2⟩

abbrev complex := Strata.chain (overK (delta (D b))) (dsq b)
  (part k y w o) (fun _ _ hx => L.part_d hx)

def times (y w : J → I) (o : Option I) (e : p+q=n) :
    part k y w o p →ₗ[k] part k y w o q →ₗ[k] part k y w o n where
  toFun x := {
    toFun z := ⟨x.val*z.val,e ▸ part_mul (n:=p) (q:=q) x.property z.property⟩
    map_add' z t := Subtype.ext (mul_add x.val z.val t.val)
    map_smul' a z := Subtype.ext (mul_smul_comm (parameter I a) x.val z.val) }
  map_add' x z := LinearMap.ext fun r => Subtype.ext (add_mul x.val z.val r.val)
  map_smul' a x := LinearMap.ext fun r => Subtype.ext (smul_mul_assoc (parameter I a) x.val r.val)

def source : DiagonalDGA.Algebra.{u,max u v} k where
  c := L.complex
  u := ⟨1,part_one _ _ _ _⟩
  m := times y w o
  du := Subtype.ext (by
    change delta (D b) 1 = 0
    rw [delta_apply,map_one,one_mul,mul_one,sub_self])
  unit x := ⟨Subtype.ext (one_mul x.val),Subtype.ext (mul_one x.val)⟩
  assoc _ _ x z t := Subtype.ext (mul_assoc x.val z.val t.val)
  leibniz {p q n} e x z := by
    apply Subtype.ext
    change delta (D b) (x.val*z.val) = _
    rw [delta_mul,parity_twist p x.val x.property.1.1]
    unfold DiagonalWeights.twist
    split <;> rfl

open Characteristic.Corner
def projector : Idem L.polarized.algebra where
  e := ⟨B.project j₀,L.clean_project Finset.univ⟩
  d := Subtype.ext (B.closed j₀)
  sq := Subtype.ext (B.idem j₀)

#print axioms part_d
#print axioms projector
#print axioms source
end Layout


end Residual
end Axis
end HigherReconstruction.Characteristic.K
