import HigherReconstruction.D5NativeKMSpec

/-! Structure-sheaf localization on the two exact first KM chart spectra and their
overlap, along one fixed denominator on the original completed base. The algebra
map is restriction of actual sections. No tilting-module locality is asserted. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u

abbrev nativeSpecTopSections (A : CommRingCat.{u}) : CommRingCat.{u} :=
  (Spec A).presheaf.obj (op ⊤)

abbrev nativeSpecBasicSections (A : CommRingCat.{u}) (a : A) : CommRingCat.{u} :=
  (Spec A).presheaf.obj (op (PrimeSpectrum.basicOpen a))

def nativeSpecBasicRestriction (A : CommRingCat.{u}) (a : A) :
    nativeSpecTopSections A ⟶ nativeSpecBasicSections A a :=
  (Spec A).presheaf.map
    (homOfLE (show (PrimeSpectrum.basicOpen a : (Spec A).Opens) ≤ ⊤ from le_top)).op

def nativeSpecBasicScalar (A : CommRingCat.{u}) (a : A) :
    Algebra (nativeSpecTopSections A) (nativeSpecBasicSections A a) :=
  (nativeSpecBasicRestriction A a).hom.toAlgebra

def nativeSpecSectionValue (A : CommRingCat.{u}) (a : A) : nativeSpecTopSections A :=
  (Scheme.ΓSpecIso A).inv a

theorem nativeSpecBasicSections_localizes (A : CommRingCat.{u}) (a : A) :
    letI := nativeSpecBasicScalar A a
    IsLocalization.Away (nativeSpecSectionValue A a) (nativeSpecBasicSections A a) := by
  let W : (Spec A).Opens := PrimeSpectrum.basicOpen a
  let P : CommRingCat.{u} := nativeSpecTopSections A
  let D : CommRingCat.{u} := nativeSpecBasicSections A a
  let e : A ≃+* P := (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
  let r : P ⟶ D := nativeSpecBasicRestriction A a
  letI : Algebra A D := StructureSheaf.openAlgebra A (op W)
  haveI : IsLocalization.Away a D := StructureSheaf.IsLocalization.to_basicOpen A a
  have hcomp (x : A) : algebraMap A D x = r (e x) := by
    change StructureSheaf.toOpen A W x = _
    exact congrArg (fun g : A ⟶ D => g x) (Scheme.toOpen_eq A W)
  have hmap : (algebraMap A D).comp e.symm.toRingHom = r.hom := by
    apply RingHom.ext
    intro x
    change algebraMap A D (e.symm x) = r x
    simpa only [e.apply_symm_apply] using hcomp (e.symm x)
  have halg : ((algebraMap A D).comp e.symm.toRingHom).toAlgebra =
      nativeSpecBasicScalar A a :=
    congrArg (fun g : P →+* D => g.toAlgebra) hmap
  have hloc := IsLocalization.isLocalization_of_base_ringEquiv (Submonoid.powers a) D e
  letI : Algebra P D := nativeSpecBasicScalar A a
  change IsLocalization.Away (e a) D
  simpa only [Submonoid.map_powers, halg, IsLocalization.Away] using hloc

theorem nativeSpecBasePrincipal_preimage {R A : CommRingCat.{u}} (f : R ⟶ A) (s : R) :
    (Spec.map f) ⁻¹ᵁ (PrimeSpectrum.basicOpen s) = PrimeSpectrum.basicOpen (f s) := by
  change TopologicalSpace.Opens.comap (PrimeSpectrum.comap f.hom)
    (PrimeSpectrum.basicOpen s) = PrimeSpectrum.basicOpen (f s)
  exact PrimeSpectrum.comap_basicOpen f.hom s

end HigherReconstruction.D5ActualAffine

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine

universe u
variable {K : Type u} [Field K]

private theorem nativeScalar_apply (c : K) {B : CommRingCat.{u}}
    (f : completedBaseRingObj c ⟶ B) (s : Local.BaseRing c) :
    chartScalar c (Spec.map f) ⊤ le_rfl s = nativeSpecSectionValue B (f s) := by
  have h : chartScalar c (Spec.map f) ⊤ le_rfl = f ≫ (Scheme.ΓSpecIso B).inv := by
    simpa only [chartScalar, Scheme.Hom.appLE_eq_app] using
      (Scheme.ΓSpecIso_inv_naturality f).symm
  exact congrArg (fun g : completedBaseRingObj c ⟶ nativeSpecTopSections B => g s) h

theorem kmChart_basePrincipal_preimage (c : K) (d : Side (Local.BaseRing c))
    (s : Local.BaseRing c) :
    (chartStructure c d) ⁻¹ᵁ (PrimeSpectrum.basicOpen s) =
      PrimeSpectrum.basicOpen ((chartCoeff c d) s) :=
  nativeSpecBasePrincipal_preimage (chartCoeff c d) s

theorem kmOverlap_basePrincipal_preimage (c : K) (d : Side (Local.BaseRing c))
    (s : Local.BaseRing c) :
    (overlapStructure c d) ⁻¹ᵁ (PrimeSpectrum.basicOpen s) =
      PrimeSpectrum.basicOpen ((overlapCoeff c d) s) :=
  nativeSpecBasePrincipal_preimage (overlapCoeff c d) s

theorem kmChart_nativeBasePrincipal_localizes (c : K) (d : Side (Local.BaseRing c))
    (s : Local.BaseRing c) :
    letI := nativeSpecBasicScalar (chartRing c d) ((chartCoeff c d) s)
    IsLocalization.Away ((chartNativeScalar c d) s)
      (nativeSpecBasicSections (chartRing c d) ((chartCoeff c d) s)) := by
  have h : (chartNativeScalar c d) s =
      nativeSpecSectionValue (chartRing c d) ((chartCoeff c d) s) :=
    nativeScalar_apply c (chartCoeff c d) s
  rw [h]
  exact nativeSpecBasicSections_localizes (chartRing c d) ((chartCoeff c d) s)

theorem kmOverlap_nativeBasePrincipal_localizes (c : K) (d : Side (Local.BaseRing c))
    (s : Local.BaseRing c) :
    letI := nativeSpecBasicScalar (overlapRing c d) ((overlapCoeff c d) s)
    IsLocalization.Away ((overlapNativeScalar c d) s)
      (nativeSpecBasicSections (overlapRing c d) ((overlapCoeff c d) s)) := by
  have h : (overlapNativeScalar c d) s =
      nativeSpecSectionValue (overlapRing c d) ((overlapCoeff c d) s) :=
    nativeScalar_apply c (overlapCoeff c d) s
  rw [h]
  exact nativeSpecBasicSections_localizes (overlapRing c d) ((overlapCoeff c d) s)

#print axioms HigherReconstruction.D5ActualAffine.nativeSpecBasicSections_localizes
#print axioms HigherReconstruction.D5ActualAffine.nativeSpecBasePrincipal_preimage
#print axioms kmChart_basePrincipal_preimage
#print axioms kmOverlap_basePrincipal_preimage
#print axioms kmChart_nativeBasePrincipal_localizes
#print axioms kmOverlap_nativeBasePrincipal_localizes

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
end
