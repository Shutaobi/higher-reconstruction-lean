import HigherReconstruction.HHBarCharPresentation
import HigherReconstruction.HHBarCharStrict

/-!
The primitive subcomplex of the bar coalgebra is the suspended actual
matrix complex. The differential there is **minus** the matrix differential.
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


def realize (k : Type*) [Field k] (T : Finset I) :
    Words k (Index k T) →ₗ[k] ordinary k I := (decode k T).comp corestrict

theorem realize_letter (v : L k T) : realize k T (letter v) = decode k T v := by
  rw [realize,LinearMap.comp_apply,cogenerator]

theorem prim_grade {z : Words k (Index k T)} (h : z ∈ prim k g p) :
    realize k T z ∈ good k T (p+1) := by
  apply decode_degree
  intro i hi
  have ne := Finsupp.mem_support_iff.mp hi
  rw [corestrict_coeff,coeff_eval] at ne
  have e : degree g [i] = p :=
    (Finsupp.mem_supported k _).mp h.1 (Finsupp.mem_support_iff.mpr ne)
  simp only [BarTriangular.degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,g] at e
  omega

theorem prim_encode (x : space k T (p+1)) :
    letter (encode x) ∈ prim k g p := by
  refine ⟨letter_grade ?_,encode x,rfl⟩
  intro i hi
  rw [g,homogeneous x hi,add_sub_cancel_right]

theorem realizes_inj {z w : Words k (Index k T)} (hz : z ∈ prim k g p)
    (hw : w ∈ prim k g q) (e : realize k T z = realize k T w) : z = w := by
  obtain ⟨u,rfl⟩ := hz.2
  obtain ⟨v,rfl⟩ := hw.2
  rw [realize_letter,realize_letter] at e
  rw [injective e]

variable [CharZero k] (ad : Adapted T b)
theorem letter_d (v : L k T) :
    (source ad).bar.b (letter v) = -letter (deriv ad v) := by
  change (source ad).b (letter v) = -letter (deriv ad v)
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,neg_add]
  | single i r =>
    rw [show Finsupp.single i r = r • Finsupp.single i (1:k) by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,map_smul,map_smul,map_smul,
      letter_single,one_smul,RawDG.unary_word,RawDG.m,map_neg,smul_neg]
    rfl

theorem realize_d {z : Words k (Index k T)} (h : z ∈ prim k g p) :
    realize k T ((source ad).bar.b z) = -delta (D b) (realize k T z) := by
  obtain ⟨v,rfl⟩ := h.2
  rw [letter_d,map_neg,realize_letter,realize_letter,decode_d]

theorem prim_closed {z : Words k (Index k T)} (h : z ∈ prim k g p) :
    (source ad).bar.b z = 0 ↔ delta (D b) (realize k T z) = 0 := by
  constructor
  · intro e
    have f := realize_d ad h
    rw [e,map_zero,eq_comm,neg_eq_zero] at f
    exact f
  · intro e
    apply realizes_inj ((source ad).bar.b_prim h) ((prim k g (p+1)).zero_mem)
    rw [realize_d ad h,e,map_zero,neg_zero]

def pointCycle {p : ℤ} (x : (source ad).bar.pointCycles p) :
    cycles (ordinaryK b) (p+1) :=
  ⟨⟨realize k T x.val,(prim_grade x.property.1).1⟩,
    Subtype.ext ((prim_closed ad x.property.1).mp x.property.2)⟩

#print axioms realize_d
#print axioms pointCycle
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
