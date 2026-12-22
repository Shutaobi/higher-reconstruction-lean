import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetInputs31
import HigherReconstruction.DiagonalBRTVActualSYReferenceBoundedRealization31
import HigherReconstruction.DiagonalSelectedTwMixed

/-! The same constructed-projective comparison on the literal input
fibre, not only on the normalizer's presentation. Both consumers
retain the actual coherent reference singularity for one fixed R. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian
open SYStalk.OmegaCup31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [DecidableEq I]
  [CommRing R] [_root_.Algebra k R] [IsLocalRing R]
  {F : P k I} {s : Fibre k R F}

def actualSYReferenceLiteralFullSource21 (a : Affine F)
    (p : ConstructedProjectiveQuartetInputs31 s) :
    Singularity.FullSource s (actualSYReferenceSingularity31 k (R:=R)) :=
  ⟨p.orlov31 a, p.entry31 a, actualSYReferenceKoszul31 k s⟩

#print axioms actualSYReferenceLiteralFullSource21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre

namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open FormalDiagonalHessian BRTV BRTV.SYStalk.OmegaCup31
variable {k R : Type} [Field k] [CommRing R] [_root_.Algebra k R] [IsLocalRing R]

/-- Only a family of the named original fibre-level packets is
assumed. No equivalence with an arbitrary historically chosen Z is
used, and the input packet is on the very same `Fibre.ofEquiv e`. -/
theorem actualSYReferenceBRTVon_of_literalFibrePackets21
    (packets : ∀ {I : Type} [Fintype I] [DecidableEq I]
      (q : P k I), q ≠ 0 → q ∈ IsLocalRing.maximalIdeal (P k I)^2 →
      ∀ e : R ≃ₐ[k] Hyp q,
        Nonempty (Fibre.ConstructedProjectiveQuartetInputs31 (Fibre.ofEquiv e))) :
    BRTVon (actualSYReferenceSingularity31 k (R:=R)) := by
  intro I finI decI q nz hd e
  obtain ⟨p⟩ := packets q nz hd e
  exact ⟨Fibre.actualSYReferenceLiteralFullSource21 (BRTV.affine nz) p⟩

#print axioms actualSYReferenceBRTVon_of_literalFibrePackets21
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
