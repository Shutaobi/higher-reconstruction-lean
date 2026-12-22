import HigherReconstruction.DiagonalBRTVLiteralFiniteClosedMatrixTree21
import HigherReconstruction.DiagonalBRTVLiteralClosedRetractFixedReads21

/-! Read two already specified literal closed trees over one fixed coefficient
field. The three cases preserve exact original indices and stored maps. No
existence of a descended tree is asserted here. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} {I : Type v} [Field k]
  {F : MvPowerSeries I k} {L : Subfield k} {f : LiteralTreeLiftedPotential21 F L}
  {K : Label F}

local notation "ψ" => algebraMap k (MvPowerSeries I k)
local notation "φ" => algebraMap L (MvPowerSeries I L)
local notation "g" => MvPowerSeries.map (σ:=I) L.subtype
local notation "OldTree" => LiteralFiniteClosedMatrixTree21 ψ
local notation "SmallTree" => LiteralFiniteClosedMatrixTree21 φ
local notation "liftLabel" => literalTreeChosenFactorLabel21

inductive LiteralClosedTreeCoefficientRead21
    (dK : LiteralTreeCoefficientFactor21 K.down L f) :
    {Z : Label F} → (dZ : LiteralTreeCoefficientFactor21 Z.down L f) →
    OldTree K Z → SmallTree (liftLabel dK) (liftLabel dZ) → Prop where
  | seed : LiteralClosedTreeCoefficientRead21 dK dK
      FiniteWitnessTree21.seed FiniteWitnessTree21.seed
  | retract {Q T : Label F} {n : ℤ}
      {dQ : LiteralTreeCoefficientFactor21 Q.down L f}
      {dT : LiteralTreeCoefficientFactor21 T.down L f}
      (r : (literalCoeffRetractTable21 k F).FiniteClosedGradedRetract21 Q T n)
      (s : (literalCoeffRetractTable21 L f.val).FiniteClosedGradedRetract21
        (liftLabel dQ) (liftLabel dT) n)
      (hi : (raw φ s.inc.val).map g = raw ψ (q:=Q) (r:=T) (n:=n) r.inc.val)
      (hp : (raw φ s.proj.val).map g = raw ψ (q:=T) (r:=Q) (n:=(-n)) r.proj.val)
      (hh : (raw φ s.homotopy).map g = raw ψ (q:=Q) (r:=Q) (n:=(-1)) r.homotopy)
      {t : OldTree K T} {t₀ : SmallTree (liftLabel dK) (liftLabel dT)}
      (read : LiteralClosedTreeCoefficientRead21 dK dT t t₀) :
      LiteralClosedTreeCoefficientRead21 dK dQ
        (FiniteWitnessTree21.retract ⟨n,r⟩ t) (FiniteWitnessTree21.retract ⟨n,s⟩ t₀)
  | standardCone {Q T : Label F}
      {dQ : LiteralTreeCoefficientFactor21 Q.down L f}
      {dT : LiteralTreeCoefficientFactor21 T.down L f}
      (c : ((literal ψ F).dg).ZMap Q T 0)
      (c₀ : ((literal φ f.val).dg).ZMap (liftLabel dQ) (liftLabel dT) 0)
      (hc : (literalClosedMatrix21 φ c₀).map g = literalClosedMatrix21 ψ c)
      {left : OldTree K Q} {right : OldTree K T}
      {left₀ : SmallTree (liftLabel dK) (liftLabel dQ)}
      {right₀ : SmallTree (liftLabel dK) (liftLabel dT)}
      (readLeft : LiteralClosedTreeCoefficientRead21 dK dQ left left₀)
      (readRight : LiteralClosedTreeCoefficientRead21 dK dT right right₀)
      (dC : LiteralTreeCoefficientFactor21 (literalStandardConeOfClosed21 ψ c).down L f)
      (hLabel : liftLabel dC = literalStandardConeOfClosed21 φ c₀)
      (node : SmallTree (liftLabel dK) (liftLabel dC))
      (hNode : HEq node (show SmallTree (liftLabel dK) (literalStandardConeOfClosed21 φ c₀) from
        FiniteWitnessTree21.standardCone c₀ left₀ right₀)) :
      LiteralClosedTreeCoefficientRead21 dK dC (FiniteWitnessTree21.standardCone c left right) node

/-- An old seed can only read to the actual seed of the specified lifted
generator, with no change of factor label. -/
theorem literalClosedTreeCoefficientRead_seed_exact21
    (dK : LiteralTreeCoefficientFactor21 K.down L f)
    {d : LiteralTreeCoefficientFactor21 K.down L f}
    {t₀ : SmallTree (liftLabel dK) (liftLabel d)}
    (h : LiteralClosedTreeCoefficientRead21 dK d FiniteWitnessTree21.seed t₀) :
    d = dK ∧ HEq t₀ (show SmallTree (liftLabel dK) (liftLabel dK) from
      FiniteWitnessTree21.seed) := by
  cases h
  exact ⟨rfl,HEq.rfl⟩

#print axioms LiteralClosedTreeCoefficientRead21
#print axioms literalClosedTreeCoefficientRead_seed_exact21
end HigherReconstruction.PointRecovery.Morita.Z2
end
