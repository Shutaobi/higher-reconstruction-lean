import HigherReconstruction.DiagonalBRTVOriginalOrlovLiteralNormalizationCore31
import HigherReconstruction.DiagonalBRTVOriginalFoldCokerFunctor31

/-! Compatibility module with the original module name. It reexports
the original literal declarations via their narrow core and retains
the same free-Probe Fold comparison on the same exact endpoints. -/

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

set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

private abbrev originalOrlovFreeFoldTable31 (F : P k I) := (free F).dg

/-- The first two legs of the selected comparison. Its final identity
leg in the old S only changes the named attachment to the residue. -/
def originalOrlovOnFoldH031 :
    Table.OriginalHZeroObj31 (originalOrlovFreeFoldTable31 A.normalized.potential) ⥤ Table.OriginalHZeroObj31 U.singular.model.dg :=
  Table.Embedding.originalHZeroFunctor31 (ordinary A.normalized.potential).includeFree ⋙
    originalOrlovLiteralInverseH031 U nz

def originalOrlovFoldCokerIso31 (N : OriginalOrlovEntryNormalization31 U nz) :
    originalOrlovOnFoldH031 U nz ≅ originalFoldCokerFunctor31 U nz :=
  NatIso.ofComponents
    (fun X => (N.η (ULift.up (Z2.fold X.val))).trans
      (Fibre.originalFoldEntryIso31 U.singular (Source.presentation A e) X.val).symm)
    (fun {X Y} f => by
      obtain ⟨x,hx⟩ := (exacts ((originalOrlovFreeFoldTable31 A.normalized.potential).hom X.val Y.val) 0).mkQ_surjective f
      change Table.degreeZero x = f at hx
      rw [← hx, originalFoldCokerFunctor31_read U nz]
      exact Fibre.originalFold_eta_from_entry31 U.singular (Source.presentation A e) x.val x.property
        (N.η (ULift.up (Z2.fold X.val))) (N.η (ULift.up (Z2.fold Y.val)))
        ((originalOrlovOnFoldH031 U nz).map (Table.degreeZero x))
        (N.on_cycle (Fibre.foldEntryClosed31 x.val x.property)))

theorem originalOrlovFoldCokerIso31_read (N : OriginalOrlovEntryNormalization31 U nz)
    {X Y : (free A.normalized.potential).Obj} (x : (originalOrlovFreeFoldTable31 A.normalized.potential).ZMap X Y 0)
    (f : (⟨X⟩ : Table.OriginalHZeroObj31 (originalOrlovFreeFoldTable31 A.normalized.potential)) ⟶ ⟨Y⟩)
    (hf : f = Table.degreeZero x) :
    (originalOrlovOnFoldH031 U nz).map f ≫
      (originalOrlovFoldCokerIso31 U nz N).hom.app ⟨Y⟩ =
      (originalOrlovFoldCokerIso31 U nz N).hom.app ⟨X⟩ ≫
        Fibre.originalFoldCokerArrow31 U.singular (Source.presentation A e) x.val x.property := by
  obtain rfl := hf
  exact ((originalOrlovFoldCokerIso31 U nz N).hom.naturality (Table.degreeZero x)).trans
    (congrArg (fun g => (originalOrlovFoldCokerIso31 U nz N).hom.app ⟨X⟩ ≫ g)
      (originalFoldCokerFunctor31_read U nz x))

#print axioms originalOrlovOnFoldH031
#print axioms originalOrlovFoldCokerIso31
#print axioms originalOrlovFoldCokerIso31_read
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
