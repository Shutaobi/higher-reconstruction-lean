import HigherReconstruction.DiagonalBRTVActualSYCokerDGRouteNormalization31
import HigherReconstruction.DiagonalBRTVActualSYReferenceFoldedPV31
import HigherReconstruction.KPChart

/- Applied to the native singular-Yoneda model of the very same R.
   The PV map is the unfurled equation (2.19), not the folded cokernel
   followed by an unidentified stable isomorphism. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31

open CategoryTheory PointRecovery PointRecovery.Morita DiagonalRight
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed
open BoundedCoh BoundedQuotient StalkBounded
open scoped Classical

variable (k : Type) [Field k] {I R : Type} [Fintype I] [CommRing R]
  [Algebra k R] [IsLocalRing R] {F : P k I} (s : Fibre k R F)

/-- All splittings of the actual coordinate regular sequence, on a fixed
fibre, with precisely its coherent cokernel-to-residue arrow. -/
theorem actualSYReferenceAllOriginalKoszul21 :
    Koszul s (actualSYReferenceSingularity31 k (R:=R)) := by
  intro _ hF h b hb
  let S := actualSYReferenceSingularity31 k (R:=R)
  let v := (actualSYReferenceBoundedRealization31 k (R:=R)).toStalk31
  let i := selectedPVOriginalIsoOfNative31 s h hb S v hF
  have e : i.hom = S.coh.fromMap
      (M:=s.cokernel (point hb)) (N:=Coh.residue R) (s.comparison h hb) :=
    selectedPVOriginalIsoOfNative_hom31 s h hb S v hF
  change S.model.dg.Invertible (S.coh.fromMap
    (M:=s.cokernel (point hb)) (N:=Coh.residue R) (s.comparison h hb))
  rw [← e]
  exact ⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩

/-- Build the actual chapter's fixed-presentation source. The only geometric
comparison supplied here is the dg route and its natural H⁰ cokernel marking;
there is no PV, residue-mark, or FullSource input. -/
def actualSYReferenceFullSourceFromNormalizedRoute21 (a : Affine F)
    (τ : actualSYCokerDGRoute31 k F R)
    (η : actualSYCokerDGRouteNormalization31 k s a τ) :
    Singularity.FullSource s (actualSYReferenceSingularity31 k (R:=R)) where
  orlov := actualSYOrlovOfCokerDGRoute31 k s τ
  coker := actualSYOrlovOfCokerDGRoute_entry31 k s a τ η
  pv := actualSYReferenceAllOriginalKoszul21 k s

#print axioms actualSYReferenceAllOriginalKoszul21
#print axioms actualSYReferenceFullSourceFromNormalizedRoute21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
