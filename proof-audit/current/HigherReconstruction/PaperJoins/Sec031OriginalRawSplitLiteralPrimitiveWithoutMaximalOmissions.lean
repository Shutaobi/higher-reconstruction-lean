import HigherReconstruction.HHBarCharHExtPolarFinite
import HigherReconstruction.HHBarCharHExtConclude

/-! The printed (2.1) is an arbitrary split residual series in m³.
Proposition 3.1 uses the tensor-product Koszul factorization, independently
of the maximal-omitted-coordinate normalization required in §2.3. Keep
its genuine raw columns and all residual axes; the empty adapted set is
sufficient for the literal primitive comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian
open FormalCoordinateErasure FormalSeriesPartial
open DiagonalMixed Axis.Hyper Axis.Residual Axis.Residual.Small
open PointRecovery.Corner PointRecovery.Morita
universe u v w w'
variable {k : Type u} [Field k]
  {I I' : Type v} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
variable (A : Split k I J) (B : Split k I' J')
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000

def originalRawSeed31 : A.residual → P k A.residual := (cubic A.order).choose

theorem originalRawSeedSplits31 : Splits A.h A.originalRawSeed31 :=
  (cubic A.order).choose_spec.1

theorem originalRawSeedDeep31 : Deep A.originalRawSeed31 :=
  (cubic A.order).choose_spec.2

/-- These are exactly the original Koszul tensor columns on the original
hyperbolic pairs, optional square, and the full residual series. No
maximality or vanishing of a residual partial derivative is assumed. -/
def originalRawColumns31 : I → P k I :=
  raw A.y A.w A.o A.originalRawSeed31

theorem originalRawColumnsSplit31 : Splits A.potential A.originalRawColumns31 :=
  raw_split A.originalRawSeedSplits31

theorem originalRawColumnsAdapted31 : Adapted (∅ : Finset I) A.originalRawColumns31 := by
  constructor <;> simp

theorem originalRawColumnsBlocks31 : Blocks (∅ : Finset I) A.originalRawColumns31 A.y A.w := by
  refine ⟨fun _ => Finset.notMem_empty _, A.coord.apart, A.coord.right, ?_,?_⟩
  · exact A.coord.raw_left _
  · exact A.coord.raw_right _

theorem originalRawColumnsLayout31 : Layout A.originalRawColumnsBlocks31 A.o := by
  constructor
  · intro i e
    exact A.coord.raw_square A.originalRawSeed31 e
  · intro i hi j hj
    change erase {i} (raw A.y A.w A.o A.originalRawSeed31 j) =
      raw A.y A.w A.o A.originalRawSeed31 j
    rw [raw_rest hj,erase_inline hi]

theorem originalRawColumnsHigh31 {i : I} (hi : i ∉ axes A.y A.w A.o) :
    A.originalRawColumns31 i ∈ IsLocalRing.maximalIdeal (P k I)^2 := by
  have e : prepared (∅ : Finset I) A.y A.w A.o A.originalRawSeed31 i =
      A.originalRawColumns31 i := by
    change prepared (∅ : Finset I) A.y A.w A.o A.originalRawSeed31 i =
      raw A.y A.w A.o A.originalRawSeed31 i
    rw [prepared,adapt,if_neg (by simp),erase_whole _ (by simp)]
  rw [←e]
  exact high A.originalRawSeedDeep31 ∅ hi

theorem originalRawColumnsNormal31 :
    PointRecovery.Corner.Normal A.o A.y A.w A.originalRawColumns31 := by
  constructor
  · intro i e
    refine ⟨?_,1,one_ne_zero,?_⟩
    · rintro ⟨j,rfl⟩
      exact A.coord.noRight j e
    · rw [A.originalRawColumnsLayout31.square _ e,one_smul]
  · intro i hy hw ho
    apply A.originalRawColumnsHigh31
    rw [mem_axes]
    rintro (⟨j,rfl⟩|⟨j,rfl⟩|e)
    · exact hy ⟨j,rfl⟩
    · exact hw ⟨j,rfl⟩
    · exact ho e

theorem originalRawColumnsOrigin31 (i : I) :
    constantCoeff (A.originalRawColumns31 i) = 0 := by
  by_cases e : i ∈ axes A.y A.w A.o
  · rcases mem_axes.mp e with ⟨j,rfl⟩ | ⟨j,rfl⟩ | hs
    · rw [A.originalRawColumnsBlocks31.col]
      exact constantCoeff_X _
    · rw [A.originalRawColumnsBlocks31.zero,map_zero]
    · rw [A.originalRawColumnsLayout31.square _ hs]
      exact constantCoeff_X _
  · exact DiagonalOrdinary.maximal_zero (Ideal.pow_le_self (by decide : 2 ≠ 0)
      (A.originalRawColumnsHigh31 e))

theorem originalRawColumnsShape31 : Shape A.o (Set.range A.w) A.originalRawColumns31 :=
  ordinary_shape A.originalRawColumnsBlocks31 A.originalRawColumnsNormal31 A.originalRawColumnsOrigin31

abbrev originalRawReduced31 : A.residual → P k A.residual :=
  Layout.simple A.originalRawColumns31 A.y A.w A.o

theorem originalRawReducedSplits31 : Splits A.h A.originalRawReduced31 :=
  simple_split A.originalRawColumnsSplit31

theorem originalRawReducedDeep31 : Deep A.originalRawReduced31 :=
  deep_simple A.y A.originalRawColumnsShape31

/-- Actual literal dg End of the primitive summand of the presented
UNNORMALIZED original tensor-product Koszul factorization. It is the same
B.primitive used by HExt.from_primitive, not a model chosen after contact. -/
abbrev originalRawPrimitiveDGEnd31 :=
  Characteristic.Upper.Endk (algebraMap k (DiagonalPowerBoxes.R k I))
    (A.originalRawColumnsBlocks31.primitive A.originalRawColumnsSplit31)

variable [CharZero k]

/-- Recover residual dimension, parity, and the exact reduced Koszul
zigzag from the GIVEN original primitive ends, even if the h-series has
nonmaximally omitted axes. This consumes no OnPerfect or global
normalization-invariance assertion. -/
theorem originalRawPrimitiveRecovers31
    (sq : A.o.isSome = true → ∃ a : k, a*a = -1)
    (sq' : B.o.isSome = true → ∃ a : k, a*a = -1)
    (z : Zigzag A.originalRawPrimitiveDGEnd31 B.originalRawPrimitiveDGEnd31) :
    HExt.Match A.originalRawColumns31 A.y A.w A.o B.originalRawColumns31 B.y B.w B.o :=
  HExt.from_primitive A.originalRawColumnsLayout31 B.originalRawColumnsLayout31
    sq sq' A.originalRawColumnsAdapted31 B.originalRawColumnsAdapted31
    A.originalRawColumnsSplit31 B.originalRawColumnsSplit31
    A.originalRawColumnsShape31 B.originalRawColumnsShape31 z

#print axioms originalRawColumnsSplit31
#print axioms originalRawColumnsLayout31
#print axioms originalRawColumnsShape31
#print axioms originalRawReducedSplits31
#print axioms originalRawReducedDeep31
#print axioms originalRawPrimitiveRecovers31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
