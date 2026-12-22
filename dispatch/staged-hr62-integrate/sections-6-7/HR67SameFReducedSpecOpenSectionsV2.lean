import HigherReconstruction.HR67SameFReducedLocalization
import Mathlib.AlgebraicGeometry.Scheme

/-! Every open section ring of the genuine affine scheme Spec A is
reduced when A is reduced. Inspect the ordinary structure-sheaf germs
through their actual at-prime localization isomorphisms. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u

theorem nativeSameFReducedSpec_openSections (A : CommRingCat.{u}) [IsReduced A]
    (U : (Spec A).Opens) : _root_.IsReduced ((Spec A).presheaf.obj (Opposite.op U)) := by
  constructor
  intro z hz
  obtain ⟨n, hn⟩ := hz
  refine TopCat.Presheaf.section_ext (Spec A).sheaf U z 0 ?_
  intro x hx
  let p : PrimeSpectrum A := x
  letI : p.asIdeal.IsPrime := p.isPrime
  let L := Localization.AtPrime p.asIdeal
  letI : _root_.IsReduced L := nativeSameFIsReduced_of_isLocalization p.asIdeal.primeCompl
  let e : (Spec A).presheaf.stalk x ≅ CommRingCat.of L := StructureSheaf.stalkIso A p
  let k := (Spec A).presheaf.germ U x hx ≫ e.hom
  have hnil : IsNilpotent (k.hom z) := ⟨n, by rw [← map_pow, hn, map_zero]⟩
  have h0 : k.hom z = k.hom 0 := hnil.eq_zero.trans (map_zero k.hom).symm
  apply (ConcreteCategory.bijective_of_isIso (C := CommRingCat) e.hom).1
  exact h0

#print axioms nativeSameFReducedSpec_openSections
end HigherReconstruction.D5ActualAffine
end
