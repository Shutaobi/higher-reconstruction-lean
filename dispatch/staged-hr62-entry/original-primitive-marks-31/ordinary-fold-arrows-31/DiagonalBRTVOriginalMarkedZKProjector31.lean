import HigherReconstruction.DiagonalBRTVOriginalPrimitiveResidueOnMap31
import HigherReconstruction.DiagonalBRTVOriginalRouteHZeroMarks31

/-! The precise p₀ lift to the original marked K in Z.
The actual Presentation.identify route supplies the full faithful map,
and its existing residue witness supplies the coherent chosen end mark.
No model of K in another enhancement is substituted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory
open FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Characteristic.Upper
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev originalZKObjH031 (Z : Cat.DG k L) (K : O) :
    Table.OriginalHZeroObj31 Z.world.enhancement.dg := ⟨K⟩

abbrev originalZToSHZero31 : Table.OriginalHZeroObj31 Z.world.enhancement.dg ≌
    Table.OriginalHZeroObj31 U.singular.model.dg :=
  U.original.identify.originalHZeroEquiv31

def originalZKResidueIso31 :
    (originalZToSHZero31 U).functor.obj (originalZKObjH031 Z K) ≅ originalOrlovResidueH031 U :=
  (U.original.identify.originalHZeroEquiv31_carries U.original.residue).some

/-- The actual full faithful pullback of the exact residue projector. -/
def originalZKProjector31 : originalZKObjH031 Z K ⟶ originalZKObjH031 Z K :=
  (originalZToSHZero31 U).functor.preimage
    ((originalZKResidueIso31 U).hom ≫ originalOrlovResidueProjectorMap31 U nz ≫ (originalZKResidueIso31 U).inv)

theorem originalZKProjector31_map :
    (originalZToSHZero31 U).functor.map (originalZKProjector31 U nz) =
      (originalZKResidueIso31 U).hom ≫ originalOrlovResidueProjectorMap31 U nz ≫ (originalZKResidueIso31 U).inv :=
  (originalZToSHZero31 U).functor.map_preimage _

theorem originalZKProjector31_idempotent :
    originalZKProjector31 U nz ≫ originalZKProjector31 U nz = originalZKProjector31 U nz := by
  apply (originalZToSHZero31 U).functor.map_injective
  simp only [Functor.map_comp, originalZKProjector31_map]
  let κ := originalZKResidueIso31 U
  let q := originalOrlovResidueProjectorMap31 U nz
  change (κ.hom ≫ q ≫ κ.inv) ≫ (κ.hom ≫ q ≫ κ.inv) = κ.hom ≫ q ≫ κ.inv
  calc
    _ = κ.hom ≫ ((q ≫ q) ≫ κ.inv) := by simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := by rw [originalOrlovResidueProjector_idempotent31 U nz]

def originalOrlovZKeta31 (N : OriginalOrlovPrimitiveEntryNormalization31 U nz) :
    (originalOrlovOnFoldH031 U nz).obj (originalOrlovPrimitiveH0Label31 A true) ≅
      (originalZToSHZero31 U).functor.obj (originalZKObjH031 Z K) :=
  (originalOrlovResidueEta31 U nz N).trans (originalZKResidueIso31 U).symm

theorem originalOrlovPrimitiveZKProjector31 (N : OriginalOrlovPrimitiveEntryNormalization31 U nz) :
    originalOrlovPrimitiveMap31 U nz (Table.degreeZero (normalizedPrimitiveProjCycle31 A)) ≫
      (originalOrlovZKeta31 U nz N).hom =
      (originalOrlovZKeta31 U nz N).hom ≫ (originalZToSHZero31 U).functor.map (originalZKProjector31 U nz) := by
  let η := (originalOrlovResidueEta31 U nz N).hom
  let κ := originalZKResidueIso31 U
  let p := originalOrlovPrimitiveMap31 U nz (Table.degreeZero (normalizedPrimitiveProjCycle31 A))
  let q := originalOrlovResidueProjectorMap31 U nz
  have h : p ≫ η = η ≫ q := originalOrlovPrimitiveResidueProjector31 U nz N
  rw [originalZKProjector31_map]
  change p ≫ (η ≫ κ.inv) = (η ≫ κ.inv) ≫ (κ.hom ≫ q ≫ κ.inv)
  calc
    _ = (p ≫ η) ≫ κ.inv := (Category.assoc _ _ _).symm
    _ = (η ≫ q) ≫ κ.inv := congrArg (fun g => g ≫ κ.inv) h
    _ = _ := by simp only [Category.assoc, Iso.inv_hom_id_assoc]

#print axioms originalZKResidueIso31
#print axioms originalZKProjector31
#print axioms originalZKProjector31_map
#print axioms originalZKProjector31_idempotent
#print axioms originalOrlovPrimitiveZKProjector31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
