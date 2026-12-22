import HigherReconstruction.DiagonalBRTVOriginalPrimitiveResiduePath31

/-! The named primitive object in the original presentation Z really
has local degree-zero endomorphism ring. This uses the actual marked
path to the chosen original singularity table, not an ambient J. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian MvPowerSeries DiagonalDGA
open HigherReconstruction.Periodic (Cat)
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I D} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K)
local notation "Sₚ" => rawOriginalCokerMark31 U (normalizedPrimitiveMF31 A)

theorem rawOriginalPrimitiveZ_local31 (nz : A.potential ≠ 0) :
    ∃ X : O, L.thickOf K X ∧ U.original.identify.carries X Sₚ ∧
      PointRecovery.Morita.Zigzag (Z.world.enhancement.dg.atLabel X)
        (U.singular.model.dg.atLabel Sₚ) ∧
      IsLocalRing (H0 (Z.world.enhancement.dg.atLabel X)) := by
  obtain ⟨X,hX,hmark,P⟩ := rawOriginalPrimitiveZ_named31 U nz
  have g : PointRecovery.Morita.Zigzag (Z.world.enhancement.dg.atLabel X)
      (U.singular.model.dg.atLabel Sₚ) := P.ends false
  letI : IsLocalRing (H0 (U.singular.model.dg.atLabel Sₚ)) :=
    rawOriginalPrimitiveCoker_local31 U nz
  obtain ⟨q⟩ := g.symm.viaH0
  exact ⟨X,hX,hmark,g,PointRecovery.Corner.via_local q⟩

#print axioms rawOriginalPrimitiveZ_local31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
