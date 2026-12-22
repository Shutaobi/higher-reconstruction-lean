import HigherReconstruction.DiagonalSection31LocalSummandEnd31
import HigherReconstruction.DiagonalSection31LiteralPrimitiveFiniteCohom31
import HigherReconstruction.DiagonalSection31ThroughEndOverFinite31
import HigherReconstruction.DiagonalSection31PrimitiveImageIdempotents31
import HigherReconstruction.DiagonalSection31FinitePrimitiveLocal31

/-! The arbitrary primitive-idempotent image reduction in the very
original stabilized-point model. Neither locality nor finiteness of the
image is supplied: the actual finite shifted decomposition proves
finiteness, and primitivity plus Fitting proves locality. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Data
open Characteristic.Upper PointRecovery PointRecovery.Morita
open DiagonalCurved DiagonalDGA DiagonalPowerBoxes

universe u v w
variable {k : Type u} [Field k] [CharZero k]
  {I : Type v} [Fintype I] [DecidableEq I] {J : Type w} [Fintype J]
  (D : Data k I J)

abbrev pointImagePair31 (U : DiagonalRight.Probe (R k I) (PointRecovery.curvature D.potential)) :=
  pair (algebraMap k (R k I)) U (PointRecovery.point D.full_splits)

theorem finite_hZero_of_original_point_split31
    {U : DiagonalRight.Probe (R k I) (PointRecovery.curvature D.potential)}
    (s : (D.pointImagePair31 U).Split false true)
    (sq : D.o.isSome = true → ∃ a : k, a*a = -1) :
    Module.Finite k (H0 (Endk (algebraMap k (R k I)) U)) := by
  let φ : k →+* R k I := algebraMap k (R k I)
  obtain ⟨a⟩ := PointRecovery.Morita.through φ s
  obtain ⟨_,_,⟨b⟩⟩ := KS.through_retract (D.blocks.generated D.full_splits)
  exact (a.trans b).finite_hZero_over31 φ (D.literal_primitive_cohom_finite31 sq)

theorem arbitrary_primitive_image_end31
    {U : DiagonalRight.Probe (R k I) (PointRecovery.curvature D.potential)}
    (i : (D.pointImagePair31 U).Hom false true 0)
    (p : (D.pointImagePair31 U).Hom true false 0)
    (s : (D.pointImagePair31 U).comp (zero_add 0) p i = (D.pointImagePair31 U).ident false)
    (hp : Table.Karoubi.PrimitiveHZeroIdempotent31 ((D.pointImagePair31 U).comp (zero_add 0) i p))
    (sq : D.o.isSome = true → ∃ a : k, a*a = -1) :
    Zigzag (Endk (algebraMap k (R k I)) U) (primitiveEnd D.blocks D.full_splits) := by
  let φ : k →+* R k I := algebraMap k (R k I)
  have hs : (D.pointImagePair31 U).Split false true := ⟨i,p,s⟩
  letI : Module.Finite k (H0 (Endk φ U)) := D.finite_hZero_of_original_point_split31 hs sq
  have h := Table.Karoubi.primitive_image_idempotents31 i p s hp
  have h₁ : (1 : H0 (Endk φ U)) ≠ 0 := h.1
  have hi : ∀ v : H0 (Endk φ U), v*v=v → v=0 ∨ v=1 := h.2
  exact D.local_split_end_to_literal_primitive31 hs
    (H0.finite_hZero_local_of_primitive_image31 (Endk φ U) h₁ hi)

#print axioms finite_hZero_of_original_point_split31
#print axioms arbitrary_primitive_image_end31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
end
