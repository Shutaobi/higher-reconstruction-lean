import HigherReconstruction.DiagonalBRTVLiteralFoldArrowRaw21
import HigherReconstruction.DiagonalBRTVLiteralTreeCoefficientFactor21

/-! Reflect one original inclusion row at the fixed coefficient field
and already fixed potential. The same roster index determines both
ends of every original product. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights Table.Suffix
universe u v
variable {k : Type u} {I : Type v} [Field k] {L : Subfield k}
  {F : MvPowerSeries I k} {f : LiteralTreeLiftedPotential21 F L}
  {Q : Label F} {G : ℤ → Label F} {n : ℤ}
local notation "ψ" => algebraMap k (MvPowerSeries I k)
local notation "g" => MvPowerSeries.map (σ:=I) L.subtype
variable (C : Fold (literal ψ F).dg G Q n)

private abbrev foldExLevelLabel21 (i : C.R.I) : Label F := G (Roster.level C.R i)
local notation "S" => foldExLevelLabel21 C

theorem literalFoldEx_of_coefficientReads21 (i : C.R.I)
    (dQ : LiteralTreeCoefficientFactor21 Q.down L f)
    (dI : LiteralTreeCoefficientFactor21 (S i).down L f)
    (q : ∀ j : C.R.I, Matrix (S i).down.size.idx (S j).down.size.idx (MvPowerSeries I L))
    (x : ∀ j : C.R.I, Matrix (S j).down.size.idx Q.down.size.idx (MvPowerSeries I L))
    (hq : ∀ j, (q j).map g = raw ψ (C.q i j))
    (hx : ∀ j, (x j).map g = raw ψ (C.ex j)) :
    dI.D * x i - twist n (x i * dQ.D) = -(∑ j : C.R.I, q j * x j) := by
  let r : Matrix (S i).down.size.idx Q.down.size.idx (MvPowerSeries I L) →+
      Matrix (S i).down.size.idx Q.down.size.idx (MvPowerSeries I k) :=
    { toFun := fun x => x.map g
      map_zero' := Matrix.ext fun _ _ => map_zero g
      map_add' := fun x y => Matrix.ext fun a b => map_add g (x a b) (y a b) }
  apply LiteralTreeCoefficientFactor21.matrixCoefficient_injective21 (L:=L)
  change r (dI.D * x i - twist n (x i * dQ.D)) = r (-(∑ j : C.R.I, q j * x j))
  have ha : r (dI.D * x i) = (S i).down.D * raw ψ (C.ex i) :=
    LiteralTreeCoefficientFactor21.mapProduct_read21 dI.read (hx i)
  have hb : r (x i * dQ.D) = raw ψ (C.ex i) * Q.down.D :=
    LiteralTreeCoefficientFactor21.mapProduct_read21 (hx i) dQ.read
  have ht : r (twist n (x i * dQ.D)) = twist n (r (x i * dQ.D)) := by
    unfold twist
    split
    · rfl
    · exact map_neg r _
  have hs : (∑ j : C.R.I, r (q j * x j)) =
      ∑ j : C.R.I, raw ψ (C.q i j) * raw ψ (C.ex j) :=
    Finset.sum_congr rfl fun j _ =>
      LiteralTreeCoefficientFactor21.mapProduct_read21 (hq j) (hx j)
  rw [map_sub,ha,ht,hb,map_neg,map_sum,hs]
  exact literalFoldEx_raw21 ψ C i

#print axioms literalFoldEx_of_coefficientReads21
end HigherReconstruction.PointRecovery.Morita.Z2
end
