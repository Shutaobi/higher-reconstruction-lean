import HigherReconstruction.DiagonalBRTVLiterallyFoldedPV31
import HigherReconstruction.DiagonalBRTVActualSYReferenceBoundedRealization31

/-! In the canonical SY reference, the literally folded (2.19) arrow
is the proved native PV arrow composed with the original parity-coker
isomorphism. No old S or old PV field appears. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery PointRecovery.Morita DiagonalRight
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed
open BoundedCoh BoundedQuotient StalkBounded
universe u
variable (k : Type u) [Field k] {I R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
  [Fintype I] {F : P k I} {b : I → P k I}
set_option maxHeartbeats 1350000
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 165000

variable (s : Fibre k R F)
  (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

def foldedPVCoherentIso31 :
    (⟨s.entryCok (Z2.fold (point hb))⟩ : OriginalCohCat31 R) ≅ ⟨s.cokernel (point hb)⟩ where
  hom := (s.isoCok (point hb)).symm.toLinearMap
  inv := (s.isoCok (point hb)).toLinearMap
  hom_inv_id := LinearMap.ext (s.isoCok (point hb)).apply_symm_apply
  inv_hom_id := LinearMap.ext (s.isoCok (point hb)).symm_apply_apply

private abbrev refPVFunctor31 (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] :=
  OriginalCohCat31.projectionFunctor31 (actualSYReferenceSingularity31 k (R:=R))

def actualSYReferenceFoldedPVIso31 (hF : F ≠ 0) :
    (refPVFunctor31 k R).obj ⟨s.entryCok (Z2.fold (point hb))⟩ ≅
      (refPVFunctor31 k R).obj ⟨Coh.residue R⟩ :=
  ((refPVFunctor31 k R).mapIso (foldedPVCoherentIso31 k s hb)).trans
    (selectedPVOriginalIsoOfNative31 s h hb (actualSYReferenceSingularity31 k)
      (actualSYReferenceBoundedRealization31 k).toStalk31 hF)

theorem actualSYReferenceFoldedPVIso_hom31 (hF : F ≠ 0) :
    (actualSYReferenceFoldedPVIso31 k s h hb hF).hom =
      (refPVFunctor31 k R).map (show
        (⟨s.entryCok (Z2.fold (point hb))⟩ : OriginalCohCat31 R) ⟶ ⟨Coh.residue R⟩
          from s.foldedPVEntryArrow31 h hb) := by
  let Q := refPVFunctor31 k R
  let X : OriginalCohCat31 R := ⟨s.entryCok (Z2.fold (point hb))⟩
  let Z : OriginalCohCat31 R := ⟨Coh.residue R⟩
  let i := foldedPVCoherentIso31 k s hb
  let a := selectedCohAlpha31 s h hb
  let v := (actualSYReferenceBoundedRealization31 k (R:=R)).toStalk31
  change Q.map i.hom ≫ (selectedPVOriginalIsoOfNative31 s h hb (actualSYReferenceSingularity31 k) v hF).hom =
    Q.map (show X ⟶ Z from s.foldedPVEntryArrow31 h hb)
  calc
    _ = Q.map i.hom ≫ Q.map a := congrArg (fun t => Q.map i.hom ≫ t)
      (selectedPVOriginalIsoOfNative_hom31 s h hb (actualSYReferenceSingularity31 k) v hF)
    _ = Q.map (i.hom ≫ a) := (Q.map_comp i.hom a).symm
    _ = _ := rfl

theorem actualSYReferenceFoldedPVIso_Theta31 (hF : F ≠ 0) :
    (actualSYReferenceFoldedPVIso31 k s h hb hF).hom =
      boundedThetaHZero31 k (StalkComplex.morphism
        (M:=s.entryCok (Z2.fold (point hb))) (N:=Coh.residue R) (s.foldedPVEntryArrow31 h hb)) :=
  (actualSYReferenceFoldedPVIso_hom31 k s h hb hF).trans
    (actualSYReferenceSingularity_fromMap31 k (s.foldedPVEntryArrow31 h hb))

theorem actualSYReferenceFoldedPV_invertible31 (hF : F ≠ 0) :
    (actualSYReferenceModel31 k (R:=R)).dg.Invertible
      ((actualSYReferenceSingularity31 k (R:=R)).coh.fromMap
        (M:=s.entryCok (Z2.fold (point hb))) (N:=Coh.residue R) (s.foldedPVEntryArrow31 h hb)) := by
  let i := actualSYReferenceFoldedPVIso31 k s h hb hF
  have e : i.hom =
      (actualSYReferenceSingularity31 k (R:=R)).coh.fromMap
        (M:=s.entryCok (Z2.fold (point hb))) (N:=Coh.residue R) (s.foldedPVEntryArrow31 h hb) :=
    actualSYReferenceFoldedPVIso_hom31 k s h hb hF
  rw [← e]
  exact ⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩

#print axioms foldedPVCoherentIso31
#print axioms actualSYReferenceFoldedPVIso31
#print axioms actualSYReferenceFoldedPVIso_hom31
#print axioms actualSYReferenceFoldedPVIso_Theta31
#print axioms actualSYReferenceFoldedPV_invertible31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
