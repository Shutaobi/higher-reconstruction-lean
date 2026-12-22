import HROriginalKMOriginalFieldFibreOverWire
import HROriginalKMOriginalArcChartFunctor

/-! Functorial maps between the literal field fibres of old original
charts. The arbitrary test field and its map on the actual completed
target are held fixed. Both affine-chart generators and the field
scalars have the certified reads, so pair/triple maps are unambiguous. -/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalChartFieldFibre
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalWireArcEquation
open HROriginalKMOriginalArcChartFunctor HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K E E' F : Type u} [Field K] [CharZero K] [CommRing E] [CommRing E'] [Field F]
variable (c : K) (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E)
variable (q' : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E')
variable (a : E →+* E') (ha : a.comp q = q')
variable (i : K) (hi : i ^ 2 = -1) (ρ : Local.BaseRing c →+* F)

local notation "T" => originalChartFieldFibreRing c q i hi ρ
local notation "T'" => originalChartFieldFibreRing c q' i hi ρ

include ha in
private theorem originalChartFieldFibreMap_cocone :
    CommRingCat.ofHom q ≫ CommRingCat.ofHom
      ((originalChartFieldFibre_oldWireRead c q' i hi ρ).comp a) =
    CommRingCat.ofHom ((ρ.comp (morphism c)).comp (wireToAffineArc c i hi)) ≫
      CommRingCat.ofHom (originalChartFieldFibre_scalar c q' i hi ρ) := by
  rw [CommRingCat.ofHom_comp, ← Category.assoc, ← CommRingCat.ofHom_comp, ha]
  exact (originalChartFieldFibre_isPushout_overWire c q' i hi ρ).w

def originalChartFieldFibreMap : T →+* T' :=
  ((originalChartFieldFibre_isPushout_overWire c q i hi ρ).desc
    (CommRingCat.ofHom ((originalChartFieldFibre_oldWireRead c q' i hi ρ).comp a))
    (CommRingCat.ofHom (originalChartFieldFibre_scalar c q' i hi ρ))
    (originalChartFieldFibreMap_cocone c q q' a ha i hi ρ)).hom

theorem originalChartFieldFibreMap_old (z : E) :
    originalChartFieldFibreMap c q q' a ha i hi ρ (originalChartFieldFibre_oldWireRead c q i hi ρ z) =
      originalChartFieldFibre_oldWireRead c q' i hi ρ (a z) := by
  have h := (originalChartFieldFibre_isPushout_overWire c q i hi ρ).inl_desc
    (CommRingCat.ofHom ((originalChartFieldFibre_oldWireRead c q' i hi ρ).comp a))
    (CommRingCat.ofHom (originalChartFieldFibre_scalar c q' i hi ρ))
    (originalChartFieldFibreMap_cocone c q q' a ha i hi ρ)
  exact congrArg (fun (b : CommRingCat.of E ⟶ CommRingCat.of T') => b.hom z) h

theorem originalChartFieldFibreMap_scalar (z : F) :
    originalChartFieldFibreMap c q q' a ha i hi ρ (originalChartFieldFibre_scalar c q i hi ρ z) =
      originalChartFieldFibre_scalar c q' i hi ρ z := by
  have h := (originalChartFieldFibre_isPushout_overWire c q i hi ρ).inr_desc
    (CommRingCat.ofHom ((originalChartFieldFibre_oldWireRead c q' i hi ρ).comp a))
    (CommRingCat.ofHom (originalChartFieldFibre_scalar c q' i hi ρ))
    (originalChartFieldFibreMap_cocone c q q' a ha i hi ρ)
  exact congrArg (fun (b : CommRingCat.of F ⟶ CommRingCat.of T') => b.hom z) h

theorem originalChartFieldFibreMap_ext (l r : T →+* T')
    (hold : l.comp (originalChartFieldFibre_oldWireRead c q i hi ρ) =
      r.comp (originalChartFieldFibre_oldWireRead c q i hi ρ))
    (hbase : l.comp (originalChartFieldFibre_scalar c q i hi ρ) =
      r.comp (originalChartFieldFibre_scalar c q i hi ρ)) : l = r := by
  apply congrArg (fun p : CommRingCat.of T ⟶ CommRingCat.of T' => p.hom)
  apply (originalChartFieldFibre_isPushout_overWire c q i hi ρ).hom_ext
  · simpa only [← CommRingCat.ofHom_comp] using congrArg CommRingCat.ofHom hold
  · simpa only [← CommRingCat.ofHom_comp] using congrArg CommRingCat.ofHom hbase

#print axioms originalChartFieldFibreMap_old
#print axioms originalChartFieldFibreMap_scalar
#print axioms originalChartFieldFibreMap_ext
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalChartFieldFibre
