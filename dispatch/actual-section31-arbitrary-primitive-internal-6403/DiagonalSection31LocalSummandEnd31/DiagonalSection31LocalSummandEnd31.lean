import HigherReconstruction.DiagonalMoritaPrimitive
import HigherReconstruction.HHBarCharHyperDecompose
import HigherReconstruction.HHBarCharHExtPolarInput

/-! The internal Krull--Schmidt step in the actual original point.
Once the end ring of the image is shown local, its original degree-zero
split becomes a finite graded factorization through the chosen primitive.
The resulting opposite-degree maps give the original cone-span of dg ends.
For a primitive idempotent the image-locality proof is a separate step;
this lemma is not the terminal Proposition 3.1. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Data
open Characteristic.Upper PointRecovery PointRecovery.Morita
open DiagonalCurved DiagonalDGA DiagonalPowerBoxes

universe u v w
variable {k : Type u} [Field k] [CharZero k]
  {I : Type v} [Fintype I] [DecidableEq I] {J : Type w} [Fintype J]
  (D : Data k I J)

theorem local_split_end_to_literal_primitive31
    {U : DiagonalRight.Probe (R k I) (curvature D.potential)}
    (s : (pair (algebraMap k (R k I)) U (PointRecovery.point D.full_splits)).Split false true)
    (hl : IsLocalRing (H0 (Endk (algebraMap k (R k I)) U))) :
    Zigzag (Endk (algebraMap k (R k I)) U) (primitiveEnd D.blocks D.full_splits) := by
  let φ : k →+* R k I := algebraMap k (R k I)
  obtain ⟨a⟩ := PointRecovery.Morita.through φ s
  obtain ⟨_,_,⟨b⟩⟩ := KS.through_retract (D.blocks.generated D.full_splits)
  haveI hU : IsLocalRing (H0 (Endk φ U)) := hl
  haveI hP : IsLocalRing (H0 (primitiveEnd D.blocks D.full_splits)) :=
    primitive_local D.blocks D.full_splits D.ad D.normal D.chart.clean.2
  haveI hDGU : IsLocalRing (H0 (endDG U)) := Corner.via_local (KS.localIso φ U)
  haveI hDGP : IsLocalRing (H0 (endDG (D.blocks.primitive D.full_splits))) :=
    Corner.via_local (KS.localIso φ (D.blocks.primitive D.full_splits))
  obtain ⟨z⟩ := (a.trans b).comparison φ
  exact Zigzag.viaComparison z

#print axioms local_split_end_to_literal_primitive31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
end
