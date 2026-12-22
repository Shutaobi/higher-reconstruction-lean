import HigherReconstruction.PeifferCountFiniteWitnessTreeCover21
import HigherReconstruction.DiagonalBRTVLiteralTreeCoefficientCone21
import HigherReconstruction.DiagonalBRTVActualLiteralRetractCommonCoefficient21
import HigherReconstruction.DiagonalBRTVLiteralFiniteClosedMatrixTree21

/-! One countable subfield and one lifted potential for the supplied
original finite literal tree. Each cone keeps its exact closed first
arrow and signed block, and every retract keeps its two same-degree
closed matrices and native degree minus one boundary. No quasi-isomorphism
or representability proof is descended. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open ContactDescent.Small
universe u v
variable {k : Type u} {I : Type v} [Field k] {F : MvPowerSeries I k}
private abbrev literalTreeCoverScalar21 (k : Type u) [Field k] (I : Type v) :=
  algebraMap k (MvPowerSeries I k)
private abbrev literalTreeCoverTable21 (k : Type u) [Field k] (F : MvPowerSeries I k) :=
  (literal (literalTreeCoverScalar21 k I) F).dg
local notation "φ₀" => literalTreeCoverScalar21 k I
local notation "L₀" => literalTreeCoverTable21 k F

private def LiteralTreeRetractPayload21 (L : Subfield k) (f : LiteralTreeLiftedPotential21 F L)
    {Q T : Label F} (r : (L₀).FiniteClosedRetractNode21 Q T) : Prop :=
  ∃ d : LiteralSignedRetractRows21 (MvPowerSeries I L) Q.down.size T.down.size,
    d.changeCoeffs21 (MvPowerSeries.map L.subtype) = literalClosedGradedRetractRows21 (φ₀) r.2 ∧
    d.Valid f.val r.1

private theorem literalTreeRetractPayload_cover21 [Finite I] {Q T : Label F}
    (r : (L₀).FiniteClosedRetractNode21 Q T) :
    Cover (fun L : Subfield k => ∀ f : LiteralTreeLiftedPotential21 F L,
      LiteralTreeRetractPayload21 L f r) := by
  refine (actualLiteralRetract_commonCoeffCover21 r.2).imp ?_
  intro L
  rintro ⟨g,d,hg,hd,hv⟩ f
  have e : g = f.val := series_injective L.subtype (hg.trans f.property.symm)
  exact ⟨d,hd,e ▸ hv⟩

variable {K Z : Label F} (t : LiteralFiniteClosedMatrixTree21 (φ₀) K Z)

def LiteralFiniteClosedTreeCoefficientPayload21 (L : Subfield k)
    (f : LiteralTreeLiftedPotential21 F L) : Prop :=
  FiniteWitnessTree21.Payload21 (fun Q => Nonempty (LiteralTreeCoefficientFactor21 Q.down L f))
    (fun {_ _} r => LiteralTreeRetractPayload21 L f r)
    (fun {_ _} x => Nonempty (LiteralTreeCoefficientCone21 x L f)) t

theorem literalFiniteClosedTree_coefficientCover21 [Finite I] :
    Cover (fun L : Subfield k => ∃ f : LiteralTreeLiftedPotential21 F L,
      LiteralFiniteClosedTreeCoefficientPayload21 t L f) := by
  have h : Cover (fun L : Subfield k => ∀ f : LiteralTreeLiftedPotential21 F L,
      LiteralFiniteClosedTreeCoefficientPayload21 t L f) :=
    FiniteWitnessTree21.coverPayload21 (LiteralTreeLiftedPotential21 F)
      (fun L f Q => Nonempty (LiteralTreeCoefficientFactor21 Q.down L f))
      (fun L f {_ _} r => LiteralTreeRetractPayload21 L f r)
      (fun L f {_ _} x => Nonempty (LiteralTreeCoefficientCone21 x L f))
      (fun Q => LiteralTreeCoefficientFactor21.cover_factor21 Q.down)
      (fun {_ _} r => literalTreeRetractPayload_cover21 r)
      (fun {_ _} x => LiteralTreeCoefficientCone21.cover_cone21 x) t
  exact ((Cover.series F).both h).imp fun _ ⟨⟨f,hf⟩,e⟩ => ⟨⟨f,hf⟩,e ⟨f,hf⟩⟩

theorem literalFiniteClosedTree_countableCoefficients21 [Finite I] :
    ∃ L : Subfield k, Countable L ∧ ∃ f : LiteralTreeLiftedPotential21 F L,
      LiteralFiniteClosedTreeCoefficientPayload21 t L f :=
  (literalFiniteClosedTree_coefficientCover21 t).get

#print axioms LiteralFiniteClosedTreeCoefficientPayload21
#print axioms literalFiniteClosedTree_coefficientCover21
#print axioms literalFiniteClosedTree_countableCoefficients21
end HigherReconstruction.PointRecovery.Morita.Z2
end
