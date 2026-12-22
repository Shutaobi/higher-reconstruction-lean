import HigherReconstruction.DiagonalBRTVLiteralClosedRetractFixedReads21
import HigherReconstruction.DiagonalBRTVFiniteClosedRetractSuffixEdge21

/-! Realize one original signed suffix leaf at the existing fixed field.
The small family is specified only on this leaf's sole active level.
The original selected inclusion, projection, and homotopy are read
without a second field choice or a new boundary representative. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Table.Suffix
universe u v
variable {k : Type u} {I : Type v} [Field k] {L : Subfield k}
  {F : MvPowerSeries I k} {f : LiteralTreeLiftedPotential21 F L}
  {Q : Label F} {G : ℤ → Label F} {ell n : ℤ}
local notation "g" => MvPowerSeries.map (σ:=I) L.subtype
local notation "φ" => algebraMap L (MvPowerSeries I L)
local notation "ψ" => algebraMap k (MvPowerSeries I k)
variable (dQ : LiteralTreeCoefficientFactor21 Q.down L f)
  (dP : LiteralTreeCoefficientFactor21 (G ell).down L f)
local notation "Q₀" => literalTreeChosenFactorLabel21 dQ
local notation "P₀" => literalTreeChosenFactorLabel21 dP

theorem literalFoldSingle_of_fixedReads21
    (r : (literal ψ F).dg.FiniteClosedGradedRetract21 Q (G ell) n)
    (a : Matrix (G ell).down.size.idx Q.down.size.idx (MvPowerSeries I L))
    (b : Matrix Q.down.size.idx (G ell).down.size.idx (MvPowerSeries I L))
    (h : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L))
    (ha : a.map g = raw ψ r.inc.val) (hb : b.map g = raw ψ r.proj.val)
    (hh : h.map g = raw ψ r.homotopy) :
    ∃ s : (literal φ f.val).dg.FiniteClosedGradedRetract21 Q₀ P₀ n,
      let C := Fold.single (G:=G) (p:=ell) (edgeOfFiniteClosedGradedRetract21 r)
      let c := Fold.single (G:=fun _ : ℤ => P₀) (p:=ell)
        (edgeOfFiniteClosedGradedRetract21 s)
      c.R = C.R ∧ (raw φ (c.q () ())).map g = raw ψ (C.q () ()) ∧
      (raw φ (c.ex ())).map g = raw ψ (C.ex ()) ∧
      (raw φ (c.ep ())).map g = raw ψ (C.ep ()) ∧
      (raw φ c.h).map g = raw ψ C.h := by
  obtain ⟨s,hi,hp,hs⟩ := literalClosedRetractCoefficient_of_fixedReads21
    dQ dP r a b h ha hb hh
  refine ⟨s,rfl,?_,hi,hp,hs⟩
  change ((0 : Matrix (G ell).down.size.idx (G ell).down.size.idx
    (MvPowerSeries I L)).map g) = 0
  exact Matrix.ext fun _ _ => map_zero g

#print axioms literalFoldSingle_of_fixedReads21
end HigherReconstruction.PointRecovery.Morita.Z2
end
