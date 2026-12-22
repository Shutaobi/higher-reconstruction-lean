import HigherReconstruction.DiagonalBRTVLiteralFoldFlatRaw21
import HigherReconstruction.DiagonalBRTVLiteralTreeCoefficientFactor21

/-! Reflect just the original Fold q-flat equation at one pair of indices
over the already fixed coefficient field. The arrays use the original
roster and exactly the original bases, so the finite sum needs no
reindexing or new table. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights Table.Suffix
universe u v
variable {k : Type u} {I : Type v} [Field k] {L : Subfield k}
  {F : MvPowerSeries I k} {Q : Label F} {G : ℤ → Label F} {n : ℤ}
local notation "ψ" => algebraMap k (MvPowerSeries I k)
local notation "g" => MvPowerSeries.map (σ:=I) L.subtype

theorem literalFoldFlat_of_coefficientReads21 (C : Fold (literal ψ F).dg G Q n)
    (D : ∀ i : C.R.I, Matrix (G (C.R.level i)).down.size.idx
      (G (C.R.level i)).down.size.idx (MvPowerSeries I L))
    (q : ∀ i j : C.R.I, Matrix (G (C.R.level i)).down.size.idx
      (G (C.R.level j)).down.size.idx (MvPowerSeries I L))
    (dRead : ∀ i, (D i).map g = (G (C.R.level i)).down.D)
    (qRead : ∀ i j, (q i j).map g = raw ψ (C.q i j))
    (i j : C.R.I) :
    D i * q i j - twist 1 (q i j * D j) = -(∑ t : C.R.I, q i t * q t j) := by
  let r : Matrix (G (C.R.level i)).down.size.idx (G (C.R.level j)).down.size.idx
      (MvPowerSeries I L) →+
      Matrix (G (C.R.level i)).down.size.idx (G (C.R.level j)).down.size.idx
      (MvPowerSeries I k) :=
    { toFun := fun x => x.map g
      map_zero' := Matrix.ext fun _ _ => map_zero g
      map_add' := fun x y => Matrix.ext fun a b => map_add g (x a b) (y a b) }
  apply LiteralTreeCoefficientFactor21.matrixCoefficient_injective21 (L:=L)
  change r (D i * q i j - twist 1 (q i j * D j)) = r (-(∑ t : C.R.I, q i t * q t j))
  have ha : r (D i * q i j) = (G (C.R.level i)).down.D * raw ψ (C.q i j) :=
    LiteralTreeCoefficientFactor21.mapProduct_read21 (dRead i) (qRead i j)
  have hb : r (q i j * D j) = raw ψ (C.q i j) * (G (C.R.level j)).down.D :=
    LiteralTreeCoefficientFactor21.mapProduct_read21 (qRead i j) (dRead j)
  have ht : r (twist 1 (q i j * D j)) = twist 1 (r (q i j * D j)) := by
    unfold twist
    split
    · rfl
    · exact map_neg r _
  have hs : (∑ t : C.R.I, r (q i t * q t j)) =
      ∑ t : C.R.I, raw ψ (C.q i t) * raw ψ (C.q t j) :=
    Finset.sum_congr rfl fun t _ =>
      LiteralTreeCoefficientFactor21.mapProduct_read21 (qRead i t) (qRead t j)
  rw [map_sub,ha,ht,hb,map_neg,map_sum,hs]
  exact literalFoldFlat_raw21 ψ C i j

#print axioms literalFoldFlat_of_coefficientReads21
end HigherReconstruction.PointRecovery.Morita.Z2
end
