import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Concrete affine closed immersion tests using the frozen Mathlib
already present: topological closed embedding and surjectivity at
every stalk. Do not introduce a replacement closed immersion class. -/
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeQuotientClosed
universe u

private theorem localizedSurjection {R S : CommRingCat.{u}} (f : R ⟶ S) (hf : Function.Surjective f.hom)
    (p : PrimeSpectrum S) :
    Function.Surjective
      (Localization.localRingHom (PrimeSpectrum.comap f.hom p).asIdeal p.asIdeal f.hom rfl) := by
  let P := (PrimeSpectrum.comap f.hom p).asIdeal
  letI : P.IsPrime := (PrimeSpectrum.comap f.hom p).isPrime
  letI : p.asIdeal.IsPrime := p.isPrime
  intro y
  obtain ⟨b, v, hy⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl y
  obtain ⟨a, ha⟩ := hf b
  obtain ⟨u, hu⟩ := hf (v : S)
  have hP : u ∈ P.primeCompl := by
    change f.hom u ∉ p.asIdeal
    rw [hu]
    exact v.property
  let w : P.primeCompl := ⟨u, hP⟩
  refine ⟨IsLocalization.mk' (Localization.AtPrime P) a w, ?_⟩
  change Localization.localRingHom P p.asIdeal f.hom rfl
    (IsLocalization.mk' (Localization.AtPrime P) a w) = _
  rw [Localization.localRingHom_mk', ha]
  have hread : (⟨f.hom w, (show f.hom w ∈ p.asIdeal.primeCompl from hP)⟩ : p.asIdeal.primeCompl) = v :=
    Subtype.ext hu
  calc
    _ = IsLocalization.mk' (Localization.AtPrime p.asIdeal) b v := by
      exact congrArg (IsLocalization.mk' (Localization.AtPrime p.asIdeal) b) hread
    _ = y := hy

theorem nativeSpec_surjection_closed (R S : CommRingCat.{u}) (f : R ⟶ S)
    (hf : Function.Surjective f.hom) : Topology.IsClosedEmbedding (Spec.map f).base :=
  PrimeSpectrum.isClosedEmbedding_comap_of_surjective S f.hom hf

theorem nativeSpec_surjection_stalk (R S : CommRingCat.{u}) (f : R ⟶ S)
    (hf : Function.Surjective f.hom) (x : Spec S) :
    Function.Surjective ((Spec.map f).stalkMap x).hom := by
  let eR := AlgebraicGeometry.StructureSheaf.stalkIso R (PrimeSpectrum.comap f.hom x)
  let eS := AlgebraicGeometry.StructureSheaf.stalkIso S x
  let m := Localization.localRingHom (PrimeSpectrum.comap f.hom x).asIdeal x.asIdeal f.hom rfl
  intro y
  obtain ⟨b, hb⟩ := localizedSurjection f hf x (eS.hom y)
  refine ⟨eR.inv b, ?_⟩
  have hR : eR.hom (eR.inv b) = b := by
    rw [← CommRingCat.comp_apply, eR.inv_hom_id, CommRingCat.id_apply]
  have hS : eS.inv (eS.hom y) = y := by
    rw [← CommRingCat.comp_apply, eS.hom_inv_id, CommRingCat.id_apply]
  have hmap : eS.inv (m (eR.hom (eR.inv b))) = (Spec.map f).stalkMap x (eR.inv b) :=
    localRingHom_comp_stalkIso_apply' f x (eR.inv b)
  rw [← hmap, hR]
  change eS.inv (m b) = y
  rw [hb, hS]

#print axioms nativeSpec_surjection_closed
#print axioms nativeSpec_surjection_stalk

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeQuotientClosed
