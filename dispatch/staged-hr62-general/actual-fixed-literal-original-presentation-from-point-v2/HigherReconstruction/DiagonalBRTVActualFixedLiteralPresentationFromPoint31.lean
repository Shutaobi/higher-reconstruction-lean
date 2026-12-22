import HigherReconstruction.DiagonalBRTVActualLiteralFixedEntryPV31
import HigherReconstruction.DiagonalBRTVRaw

/-! A given dg route which really carries the original mark to
the printed matrix factorization also carries it to the actual
coherent residue in the canonical fixed literal model. Use the
original PV arrow and original cokernel entry, not an existential
object with a similar endomorphism space. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
variable (hCokerEquiv : (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence)
local notation "S₀" => actualLiteralCanonicalSingularity31 k s a hCokerEquiv
set_option maxRecDepth 4300

def actualFixedLiteralPrintedPoint31 {b : I → P k I} (hb : DiagonalMixed.Splits F b) : (ordinary F).model.Obj :=
  (ordinary F).includeFree.obj (PointRecovery.point hb)

theorem actualFixedLiteralPrintedPoint_read31 {b : I → P k I} (hb : DiagonalMixed.Splits F b) :
    actualFixedLiteralPrintedPoint31 k hb = ULift.up (Z2.fold (PointRecovery.point hb)) := rfl

theorem actualFixedLiteralPrintedPoint_residueMatch31 (hn : F ≠ 0)
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    {b : I → P k I} (hb : DiagonalMixed.Splits F b) :
    Nonempty ((S₀).model.dg.Match (actualFixedLiteralPrintedPoint31 k hb)
      ((S₀).coh.atModule (Coh.residue R))) := by
  have hCok := actualLiteralCanonicalOrlov_coker31 k s a hCokerEquiv a (PointRecovery.point hb)
  change Nonempty ((S₀).model.dg.Match ((S₀).coh.atModule (s.cokernel (PointRecovery.point hb)))
    (actualFixedLiteralPrintedPoint31 k hb)) at hCok
  obtain ⟨C⟩ := hCok
  have hPV := actualLiteralCanonicalKoszul31 k s a hCokerEquiv a.regular hn h b hb
  obtain ⟨V⟩ := hPV.matching
  exact C.rev.combine V

variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}

def actualFixedLiteralPresentationFromPoint31 (hn : F ≠ 0)
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    {b : I → P k I} (hb : DiagonalMixed.Splits F b)
    (ρ : Route Z.world.enhancement (S₀).model)
    (hρ : ρ.carries K (actualFixedLiteralPrintedPoint31 k hb)) : Presentation (S₀) Z K where
  identify := ρ
  residue := by
    obtain ⟨m⟩ := actualFixedLiteralPrintedPoint_residueMatch31 k s a hCokerEquiv hn h hb
    exact ρ.replete (Table.Match.refl _ _) m hρ

#print axioms actualFixedLiteralPrintedPoint_read31
#print axioms actualFixedLiteralPrintedPoint_residueMatch31
#print axioms actualFixedLiteralPresentationFromPoint31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
