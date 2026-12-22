import HigherReconstruction.DiagonalBRTVOriginalRouteHZeroEquiv31
import HigherReconstruction.DiagonalBRTVOriginalFoldCokerFunctor31

/-! The exact ordinary interpretation of the original U.orlov route.
The external BRTV/EP coker normalization is isolated as the naturality
of the literal inverse of this same route, not a replacement functor.
Once supplied, its extension to Fold is proved with the fixed isoCok. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory
open FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Characteristic.Upper
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
open DiagonalClasses (exacts)
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)

local notation "s" => Source.presentation A e
local notation "𝒟" => (free A.normalized.potential).dg
local notation "ℳ" => (ordinary A.normalized.potential).model.dg
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

/-- The actual inverse of the actual Orlov route for this presentation. -/
def originalOrlovLiteralInverseH031 :
    Table.OriginalHZeroObj31 (ℳ) ⥤ Table.OriginalHZeroObj31 U.singular.model.dg :=
  ((U.orlov.forward (Source.regular_fibre A nz)).originalHZeroEquiv31).inverse

/-- The first two legs of the selected comparison. Its final identity
leg in the old S only changes the named attachment to the residue. -/
def originalOrlovOnFoldH031 :
    Table.OriginalHZeroObj31 (𝒟) ⥤ Table.OriginalHZeroObj31 U.singular.model.dg :=
  Table.Embedding.originalHZeroFunctor31 (ordinary A.normalized.potential).includeFree ⋙
    originalOrlovLiteralInverseH031 U nz

abbrev originalOrlovEntryCohObj31 (Q : Z2.Label A.normalized.potential) :
    Table.OriginalHZeroObj31 U.singular.model.dg :=
  ⟨U.singular.coh.atModule (s.entryCok Q.down)⟩

/-- BRTV Theorem 2.49 proof, with the cokernel inverse on morphisms
as in EP Theorem 2.7, expressed for the exact current U.
`U.coker` gives endpoint matching only; it does not synthesize this. -/
structure OriginalOrlovEntryNormalization31 where
  η (Q : Z2.Label A.normalized.potential) :
      (originalOrlovLiteralInverseH031 U nz).obj ⟨Q⟩ ≅ originalOrlovEntryCohObj31 U Q
  on_cycle {Q T : Z2.Label A.normalized.potential} (x : (ℳ).ZMap Q T 0) :
    (originalOrlovLiteralInverseH031 U nz).map
      (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℳ)) ⟶ ⟨T⟩ from Table.degreeZero x) ≫ (η T).hom =
      (η Q).hom ≫ U.singular.coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down)
        (s.onLiteralClosedCoker31 x)

def originalOrlovFoldCokerIso31 (N : OriginalOrlovEntryNormalization31 U nz) :
    originalOrlovOnFoldH031 U nz ≅ originalFoldCokerFunctor31 U nz :=
  NatIso.ofComponents
    (fun X => (N.η (ULift.up (Z2.fold X.val))).trans
      (Fibre.originalFoldEntryIso31 U.singular s X.val).symm)
    (fun {X Y} f => by
      obtain ⟨x,hx⟩ := (exacts ((𝒟).hom X.val Y.val) 0).mkQ_surjective f
      change Table.degreeZero x = f at hx
      rw [← hx, originalFoldCokerFunctor31_read U nz]
      exact Fibre.originalFold_eta_from_entry31 U.singular s x.val x.property
        (N.η (ULift.up (Z2.fold X.val))) (N.η (ULift.up (Z2.fold Y.val)))
        ((originalOrlovOnFoldH031 U nz).map (Table.degreeZero x))
        (N.on_cycle (Fibre.foldEntryClosed31 x.val x.property)))

theorem originalOrlovFoldCokerIso31_read (N : OriginalOrlovEntryNormalization31 U nz)
    {X Y : (free A.normalized.potential).Obj} (x : (𝒟).ZMap X Y 0)
    (f : (⟨X⟩ : Table.OriginalHZeroObj31 (𝒟)) ⟶ ⟨Y⟩)
    (hf : f = Table.degreeZero x) :
    (originalOrlovOnFoldH031 U nz).map f ≫
      (originalOrlovFoldCokerIso31 U nz N).hom.app ⟨Y⟩ =
      (originalOrlovFoldCokerIso31 U nz N).hom.app ⟨X⟩ ≫
        Fibre.originalFoldCokerArrow31 U.singular s x.val x.property := by
  obtain rfl := hf
  exact ((originalOrlovFoldCokerIso31 U nz N).hom.naturality (Table.degreeZero x)).trans
    (congrArg (fun g => (originalOrlovFoldCokerIso31 U nz N).hom.app ⟨X⟩ ≫ g)
      (originalFoldCokerFunctor31_read U nz x))

#print axioms originalOrlovLiteralInverseH031
#print axioms originalOrlovOnFoldH031
#print axioms originalOrlovFoldCokerIso31
#print axioms originalOrlovFoldCokerIso31_read
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
