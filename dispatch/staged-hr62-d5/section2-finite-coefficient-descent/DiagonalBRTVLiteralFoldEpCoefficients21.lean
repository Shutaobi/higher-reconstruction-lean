import HigherReconstruction.DiagonalBRTVLiteralFoldArrowRaw21
import HigherReconstruction.DiagonalBRTVLiteralTreeCoefficientFactor21

/-! Reflect one original projection row at the fixed coefficient field
and already fixed potential. Both signs keep their actual integer
parameters: -n in the differential, n on the right-hand sum. -/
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

private abbrev foldEpLevelLabel21 (i : C.R.I) : Label F := G (Roster.level C.R i)
local notation "S" => foldEpLevelLabel21 C

theorem literalFoldEp_of_coefficientReads21 (i : C.R.I)
    (dQ : LiteralTreeCoefficientFactor21 Q.down L f)
    (dI : LiteralTreeCoefficientFactor21 (S i).down L f)
    (q : ∀ j : C.R.I, Matrix (S j).down.size.idx (S i).down.size.idx (MvPowerSeries I L))
    (p : ∀ j : C.R.I, Matrix Q.down.size.idx (S j).down.size.idx (MvPowerSeries I L))
    (hq : ∀ j, (q j).map g = raw ψ (C.q j i))
    (hp : ∀ j, (p j).map g = raw ψ (C.ep j)) :
    dQ.D * p i - twist (-n) (p i * dI.D) = twist n (∑ j : C.R.I, p j * q j) := by
  let r : Matrix Q.down.size.idx (S i).down.size.idx (MvPowerSeries I L) →+
      Matrix Q.down.size.idx (S i).down.size.idx (MvPowerSeries I k) :=
    { toFun := fun x => x.map g
      map_zero' := Matrix.ext fun _ _ => map_zero g
      map_add' := fun x y => Matrix.ext fun a b => map_add g (x a b) (y a b) }
  apply LiteralTreeCoefficientFactor21.matrixCoefficient_injective21 (L:=L)
  change r (dQ.D * p i - twist (-n) (p i * dI.D)) = r (twist n (∑ j : C.R.I, p j * q j))
  have ha : r (dQ.D * p i) = Q.down.D * raw ψ (C.ep i) :=
    LiteralTreeCoefficientFactor21.mapProduct_read21 dQ.read (hp i)
  have hb : r (p i * dI.D) = raw ψ (C.ep i) * (S i).down.D :=
    LiteralTreeCoefficientFactor21.mapProduct_read21 (hp i) dI.read
  have ht (m : ℤ) (z : Matrix Q.down.size.idx (S i).down.size.idx (MvPowerSeries I L)) :
      r (twist m z) = twist m (r z) := by
    unfold twist
    split
    · rfl
    · exact map_neg r _
  have hs : (∑ j : C.R.I, r (p j * q j)) =
      ∑ j : C.R.I, raw ψ (C.ep j) * raw ψ (C.q j i) :=
    Finset.sum_congr rfl fun j _ =>
      LiteralTreeCoefficientFactor21.mapProduct_read21 (hp j) (hq j)
  rw [map_sub,ha,ht (-n) (p i * dI.D),hb,ht n (∑ j : C.R.I, p j * q j),map_sum,hs]
  exact literalFoldEp_raw21 ψ C i

#print axioms literalFoldEp_of_coefficientReads21
end HigherReconstruction.PointRecovery.Morita.Z2
end
