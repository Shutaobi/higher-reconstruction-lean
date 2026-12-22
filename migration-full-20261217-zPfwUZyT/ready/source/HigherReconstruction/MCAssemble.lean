import HigherReconstruction.MBClean
import HigherReconstruction.LFSource

/-! The named forward transfer can be fed as an actual operator-valued
degree-one twisting map on the integer dg Koszul algebra. Even though
coefficients forget the integer grade, the lifting in the proof of the
chosen COS source recovers this very map, at all arities. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked HHBarMap
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary
open Characteristic.K Characteristic.K.Axis.Residual PointRecovery.Morita HHPrimitive
open HHPrimitive.Anchor HHPrimitive.Anchor.Local HHBarMap.DGSide
open scoped Classical
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 4600
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I}
local notation "X" => (Assemble.dg (HExt.model b false))
local notation "Z" => (HExt.model b false)
local notation "wgt" => (susp (J I))

/-- The only conditions are the actual suspended one-output minimal
identities and the operator-valued strictly unital Taylor map on the
given retraction, expressed with LH's global minus. -/
structure Operator (A : Retraction b) where
  m : Ops k (Sigma (J I))
  empty : m [] = 0
  unary : ∀ i, m [i] = 0
  deg : ∀ w i, i ∈ (m w).support → (wgt) i = degree (wgt) w + 1
  square : ∀ w, taylor (-m) (insertionBar (wgt) (-m) (word w)) = 0
  F : Words k (Sigma (J I)) →ₗ[k] (X).T
  uncurved : F (word []) = 0
  grade : COS.Back.Weight X (wgt) 1 F
  twisting : ∀ w, F (insertionBar (wgt) (-m) (word w)) =
    -((X).d (F (word w)) + DGSide.quadratic (wgt) F (word w))
  first : ∀ n j, Assemble.put Z n (A.s n (Pi.single j 1)) = F (word [⟨n,j⟩])
  higher : ∀ w, ⟨0,vacuumColumn I⟩ ∈ w → 2 ≤ w.length → F (word w) = 0

namespace Operator
variable {A : Retraction b} (a : Operator A)

def coefficients : Rows k I (Sigma (J I)) := fun w => Native.flatMap b (a.F (word w))

theorem project : weigh a.coefficients = (Native.flatMap b).comp a.F := by
  apply HHBarMap.ext_word
  intro w
  rw [weigh_word,LinearMap.comp_apply,coefficients]

theorem products (w : List (Sigma (J I))) :
    Native.flatMap b (DGSide.quadratic (wgt) a.F (word w)) =
    ContactDescent.Small.quadratic (wgt) a.coefficients w := by
  rw [quadratic_word,map_list_sum,List.map_map,ContactDescent.Small.quadratic]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply,map_smul,Native.read_prod (a.grade p.1) (a.grade p.2),coefficients]

def forward : Forward A where
  m := a.m
  F := a.coefficients
  empty := a.empty
  unary := a.unary
  deg := a.deg
  square := a.square
  f_empty := by rw [coefficients,a.uncurved,map_zero]
  homogeneous w := by
    rw [coefficients]
    obtain ⟨x,hx⟩ := a.grade w
    rw [← hx,Native.read_put]
    exact into_grade b false _ _
  relation w := by
    rw [a.project,LinearMap.comp_apply,a.twisting,map_neg,map_add,
      Native.read_d (a.grade w),a.products,coefficients]
  first n j := by rw [coefficients,← a.first,Native.read_put]
  higher w z n := by rw [coefficients,a.higher w z n,map_zero]

theorem recovered : Native.real a.forward.map = a.F := by
  apply HHBarMap.ext_word
  intro w
  apply Native.detect (Native.real_grade a.forward.map w) (a.grade w)
  exact (Native.flat_row a.forward.map w).trans rfl

variable (h : ∀ i, MvPowerSeries.constantCoeff (b i) = 0)
variable (a₀ : Operator (canonical h))

def record {f : P k I} (s : Splits f b) : SplitRecord b (J I) :=
  Forward.record h a₀.forward s

theorem full_arrow {f : P k I} (s : Splits f b) :
    Native.real (record h a₀ s).t = a₀.F := a₀.recovered

theorem exact_section {f : P k I} (s : Splits f b) (n : ℤ) :
    (record h a₀ s).D.sec n = sec h n := rfl

theorem exact_projection {f : P k I} (s : Splits f b) (n : ℤ) :
    (record h a₀ s).D.proj n = pi h n := rfl

theorem exact_inverse {f : P k I} (s : Splits f b) (n : ℤ) :
    (record h a₀ s).original.inv n = 1 :=
  Forward.inverse_one h a₀.forward s n

/-- Every arity in the actual route is this very dg operator,
with precisely the degree sign changing +d to the raw bar's −d. -/
theorem signed_operator {f : P k I} (s : Splits f b)
    (live : Nontrivial (COS.H (Assemble.dg (HExt.model b false)) 0))
    (P₀ : Coordinates (k:=k) (SplitRecord.origin (b:=b) live)) (l : List (Sigma (J I))) :
    P₀.r (((record h a₀ s).actualUp live P₀).f l) =
      koszulSign k (degree (susp (J I)) l + 1) • a₀.F (word l) := by
  change P₀.r (P₀.r.symm ((record h a₀ s).signedRows (word l))) = _
  rw [LinearEquiv.apply_symm_apply,SplitRecord.signedRows,full_arrow,changed_word (D:=X)]

#print axioms signed_operator
#print axioms project
#print axioms products
#print axioms forward
#print axioms recovered
#print axioms record
#print axioms full_arrow
#print axioms exact_section
#print axioms exact_projection
#print axioms exact_inverse
end Operator
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
