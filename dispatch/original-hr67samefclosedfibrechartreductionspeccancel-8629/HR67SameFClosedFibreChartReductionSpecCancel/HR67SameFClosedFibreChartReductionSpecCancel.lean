import HigherReconstruction.HR67SameFClosedFibreChartReductionSpecSurjective
import HROriginalKMSpecHomBySections

/-! Cancellation on the actual chart reduction. On schemes we use the
verified uniqueness half of the affine target universal property. On
points we compare prime ideals using the very same quotient map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecHomBySections
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (U : X.Opens)

local instance nativeSameFReductionCancelChartCommRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

private theorem nativeSameFClosedFibreChartReductionRead_surjective_for_cancel :
    Function.Surjective (nativeSameFClosedFibreChartReductionRead f U) := by
  let J := nativeSameFClosedFibreChartIdeal f U
  exact Ideal.Quotient.factor_surjective (Ideal.le_radical : J ≤ J.radical)

theorem nativeSameFClosedFibreChartReductionSpec_mono :
    Mono (Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f U))) := by
  let Q := CommRingCat.of (NativeSameFClosedFibreChartRing f U)
  let P := CommRingCat.of (NativeSameFReducedClosedFibreChartRing f U)
  let r : Q ⟶ P := CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f U)
  change Mono (Spec.map r)
  constructor
  intro Y g h eq
  let G : P ⟶ Γ(Y, ⊤) := (Scheme.ΓSpecIso P).inv ≫ g.appTop
  let H : P ⟶ Γ(Y, ⊤) := (Scheme.ΓSpecIso P).inv ≫ h.appTop
  have step (k : Y ⟶ Spec P) :
      (Scheme.ΓSpecIso Q).inv ≫ (k ≫ Spec.map r).appTop =
        r ≫ ((Scheme.ΓSpecIso P).inv ≫ k.appTop) := by
    rw [Scheme.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  have c : r ≫ G = r ≫ H :=
    (step g).symm.trans ((congrArg
      (fun k : Y ⟶ Spec Q => (Scheme.ΓSpecIso Q).inv ≫ k.appTop) eq).trans (step h))
  have sr : Function.Surjective r.hom :=
    nativeSameFClosedFibreChartReductionRead_surjective_for_cancel f U
  apply affineTarget_coordinate_ext g h
  change G = H
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro y
  obtain ⟨x, hxy⟩ := sr y
  have hval : G.hom (r.hom x) = H.hom (r.hom x) :=
    congrArg (fun k : Q ⟶ Γ(Y, ⊤) => k.hom x) c
  rwa [hxy] at hval

theorem nativeSameFClosedFibreChartReductionSpec_base_injective :
    Function.Injective
      (Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f U))).base := by
  let r := nativeSameFClosedFibreChartReductionRead f U
  have sr : Function.Surjective r := nativeSameFClosedFibreChartReductionRead_surjective_for_cancel f U
  change Function.Injective (PrimeSpectrum.comap r)
  intro P Q hpq
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro y
  obtain ⟨x, rfl⟩ := sr y
  change x ∈ (PrimeSpectrum.comap r P).asIdeal ↔ x ∈ (PrimeSpectrum.comap r Q).asIdeal
  have h : (x ∈ (PrimeSpectrum.comap r P).asIdeal) = (x ∈ (PrimeSpectrum.comap r Q).asIdeal) :=
    congrArg (fun z : PrimeSpectrum (NativeSameFClosedFibreChartRing f U) => x ∈ z.asIdeal) hpq
  exact ⟨Eq.mp h, Eq.mpr h⟩

#print axioms nativeSameFClosedFibreChartReductionSpec_mono
#print axioms nativeSameFClosedFibreChartReductionSpec_base_injective
end HigherReconstruction.D5ActualAffine
end
