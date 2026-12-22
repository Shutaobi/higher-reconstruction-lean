import HigherReconstruction.HHBarCharMatrixRead

/-!
The inclusion into all endomorphisms is faithful on cohomology: if a
primitive exists in the full exterior algebra, we can compress it back to
the reduced operator algebra without changing its differential.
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

omit [CharZero k] in
theorem zero_df (x : ordinary k I) : (zero_twist ad).df 0 0 x = delta (D b) x := by
  change mixed (D b + parameter I (0:k) • (0 : ordinary k I))
    (D b + parameter I (0:k) • (0 : ordinary k I)) x = _
  rw [smul_zero,add_zero,mixed_apply,delta_apply]

include ad in
theorem reduce_primitive (hx : wt p x) (hd : delta (D b) x ∈ good k T (p+1)) :
    ∃ u : space k T p, delta (D b) u.val = delta (D b) x := by
  obtain ⟨v,_,e⟩ := (zero_twist ad).normal 0 0 x hx (by rw [zero_df]; exact hd)
  rw [zero_df] at e
  refine ⟨⟨_,e⟩,?_⟩
  change delta (D b) (x - delta (D b) v) = _
  rw [map_sub,D_eq,delta_sq,sub_zero]

omit [CharZero k] in
theorem prim_down (x : space k T p) :
    letter (encode x) ∈ prim k g (p-1) := by
  refine ⟨letter_grade ?_,encode x,rfl⟩
  intro i hi
  rw [g,homogeneous x hi]

theorem exact_iff (x : (source ad).bar.pointCycles p) :
    x ∈ (source ad).bar.pointBoundaries p ↔
      ∃ z : (ordinaryK b).X p, (ordinaryK b).d p z = (pointCycle ad x).val := by
  constructor
  · rintro ⟨z,hz,h⟩
    change (source ad).bar.b z = x.val at h
    have hh := prim_grade hz
    rw [sub_add_cancel] at hh
    refine ⟨-⟨_,hh.1⟩,Subtype.ext ?_⟩
    change delta (D b) (-realize k T z) = realize k T x.val
    rw [map_neg,← h,realize_d ad hz]
  · rintro ⟨z,h⟩
    have d : delta (D b) z.val = realize k T x.val := congrArg Subtype.val h
    obtain ⟨u,e⟩ := reduce_primitive ad z.property (by rw [d]; exact prim_grade x.property.1)
    have hu := (prim k g (p-1)).neg_mem (prim_down u)
    refine ⟨_,hu,?_⟩
    change (source ad).bar.b (-letter (encode u)) = x.val
    apply realizes_inj ((source ad).bar.b_prim hu) x.property.1
    rw [realize_d ad hu,map_neg,realize_letter,read_encode,map_neg,neg_neg,e,d]

theorem point_faithful (x y : (source ad).bar.pointCycles p) :
    (source ad).bar.point p x = (source ad).bar.point p y ↔
      cls (ordinaryK b) (p+1) (pointCycle ad x) =
      cls (ordinaryK b) (p+1) (pointCycle ad y) := by
  rw [AlgebraBar.point_eq,exact_iff,DiagonalClasses.cls_eq,DiagonalEnriched.boundary_at]
  have he : (pointCycle ad (x-y)).val = (pointCycle ad x).val - (pointCycle ad y).val :=
    Subtype.ext (map_sub (realize k T) x.val y.val)
  rw [he]

#print axioms reduce_primitive
#print axioms point_faithful
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
