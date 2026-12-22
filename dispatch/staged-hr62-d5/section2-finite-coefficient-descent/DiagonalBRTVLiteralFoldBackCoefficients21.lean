import HigherReconstruction.DiagonalBRTVLiteralFoldBackRaw21
import HigherReconstruction.DiagonalBRTVLiteralClosedRetractCoefficientArrows21

/-! At an already fixed coefficient field the original signed Fold
homotopy uses no further coefficients. The edge and child are given on
both sides; no Fold or geometric comparison is chosen by this lemma. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights Table.Suffix
universe u v w
variable {k : Type u} {I : Type v} [Field k] {L : Subfield k}
local notation "g" => MvPowerSeries.map (σ:=I) L.subtype
local notation "φ" => algebraMap L (MvPowerSeries I L)
local notation "ψ" => algebraMap k (MvPowerSeries I k)

private theorem mapFoldAddTwist21 {J : Type w} (n : ℤ)
    (x y : Matrix J J (MvPowerSeries I L)) :
    (x + twist n y).map g = x.map g + twist n (y.map g) := by
  unfold twist
  split
  · exact Matrix.ext fun i j => map_add g (x i j) (y i j)
  · exact Matrix.ext fun i j =>
      (map_add g (x i j) (-y i j)).trans
        (congrArg (fun z => g (x i j) + z) (map_neg g (y i j)))

variable {F : MvPowerSeries I k} {f : LiteralTreeLiftedPotential21 F L}
  {Q T : Label F} {m n : ℤ}
  {dQ : LiteralTreeCoefficientFactor21 Q.down L f}
  {dT : LiteralTreeCoefficientFactor21 T.down L f}
  {G : ℤ → Label F} {G₀ : ℤ → Label f.val}
local notation "Q₀" => literalTreeChosenFactorLabel21 dQ
local notation "T₀" => literalTreeChosenFactorLabel21 dT

theorem literalFoldBack_coefficientRead21
    (C : Fold (literal ψ F).dg G T (m-n))
    (c : Fold (literal φ f.val).dg G₀ T₀ (m-n))
    (e : Edge (literal ψ F).dg Q T n)
    (s : Edge (literal φ f.val).dg Q₀ T₀ n)
    (ha : (raw φ s.a).map g = raw ψ e.a)
    (hb : (raw φ s.b).map g = raw ψ e.b)
    (hh : (raw φ s.h).map g = raw ψ e.h)
    (hc : (raw φ c.h).map g = raw ψ C.h) :
    (raw φ (c.back s)).map g = raw ψ (C.back e) := by
  rw [literalFoldBack_raw21 φ c s, literalFoldBack_raw21 ψ C e, mapFoldAddTwist21, hh]
  have hprod := LiteralTreeCoefficientFactor21.mapProduct_read21 hb
    (LiteralTreeCoefficientFactor21.mapProduct_read21 hc ha)
  exact congrArg (fun u => raw ψ e.h + twist n u) hprod

#print axioms literalFoldBack_coefficientRead21
end HigherReconstruction.PointRecovery.Morita.Z2
end
