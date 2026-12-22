import HigherReconstruction.D5NativeKMSpec

/-! On each of the two exact first KM charts, the actual map on global
sections to the overlap is localization at the actual graph coordinate.
The two applications respect their respective section-ring models; equality
with the reciprocal opposite overlap is separate. This is only about O. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {K : Type u} [Field K]

abbrev kmChartTopSections (c : K) (d : Side (Local.BaseRing c)) : CommRingCat.{u} :=
  (Spec (chartRing c d)).presheaf.obj (op ⊤)

abbrev kmOverlapTopSections (c : K) (d : Side (Local.BaseRing c)) : CommRingCat.{u} :=
  (Spec (overlapRing c d)).presheaf.obj (op ⊤)

def kmChartOverlapGlobalScalar (c : K) (d : Side (Local.BaseRing c)) :
    Algebra (kmChartTopSections c d) (kmOverlapTopSections c d) :=
  (overlapToChart c d).appTop.hom.toAlgebra

def kmChartGlobalCoord (c : K) (d : Side (Local.BaseRing c)) : kmChartTopSections c d :=
  (Scheme.ΓSpecIso (chartRing c d)).inv (coord d)

/-- Perform the ΓSpec transport with abstract ring objects, without expanding
the original polynomial quotient or its Ore localization in typeclass search. -/
private theorem specAppTop_localizes {A B : CommRingCat.{u}} [Algebra A B] (a : A)
    [IsLocalization.Away a B] (f : A ⟶ B) (hf : f.hom = algebraMap A B) :
    letI := (Spec.map f).appTop.hom.toAlgebra
    IsLocalization.Away ((Scheme.ΓSpecIso A).inv a) ((Spec B).presheaf.obj (op ⊤)) := by
  let P : CommRingCat.{u} := (Spec A).presheaf.obj (op ⊤)
  let Q : CommRingCat.{u} := (Spec B).presheaf.obj (op ⊤)
  let eA : A ≃+* P := (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
  let eB : B ≃+* Q := (Scheme.ΓSpecIso B).symm.commRingCatIsoToRingEquiv
  let r : P ⟶ Q := (Spec.map f).appTop
  letI : Algebra A Q := (eB.toRingHom.comp (algebraMap A B)).toAlgebra
  haveI : IsLocalization.Away a Q :=
    (IsLocalization.isLocalization_iff_of_ringEquiv (Submonoid.powers a) eB).mp
      (inferInstance : IsLocalization.Away a B)
  have hsquare' (x : A) : eB (f.hom x) = r (eA x) :=
    congrArg (fun g : A ⟶ Q => g x) (Scheme.ΓSpecIso_inv_naturality f)
  have hsquare (x : A) : algebraMap A Q x = r (eA x) := by
    change eB (algebraMap A B x) = r (eA x)
    rw [← hf]
    exact hsquare' x
  have hmap : (algebraMap A Q).comp eA.symm.toRingHom = r.hom := by
    apply RingHom.ext
    intro x
    change algebraMap A Q (eA.symm x) = r x
    simpa only [eA.apply_symm_apply] using hsquare (eA.symm x)
  have halg : ((algebraMap A Q).comp eA.symm.toRingHom).toAlgebra =
      (Spec.map f).appTop.hom.toAlgebra :=
    congrArg (fun g : P →+* Q => g.toAlgebra) hmap
  have hloc := IsLocalization.isLocalization_of_base_ringEquiv (Submonoid.powers a) Q eA
  letI : Algebra P Q := (Spec.map f).appTop.hom.toAlgebra
  change IsLocalization.Away (eA a) Q
  simpa only [Submonoid.map_powers, halg, IsLocalization.Away] using hloc

theorem kmChartOverlap_globalSections_localizes (c : K) (d : Side (Local.BaseRing c)) :
    letI := kmChartOverlapGlobalScalar c d
    IsLocalization.Away (kmChartGlobalCoord c d) (kmOverlapTopSections c d) :=
  @specAppTop_localizes (chartRing c d) (overlapRing c d)
    (inferInstanceAs (Algebra (Chart d) (Overlap d))) (coord d)
    (Localization.isLocalization (M := Submonoid.powers (coord d))) (toOverlap c d) rfl

theorem actual_twoChartOverlap_globalSections_localizes
    (c : K) (i : {k : K // k ^ 2 = -1}) :
    (letI := kmChartOverlapGlobalScalar c (actual c i)
     IsLocalization.Away (kmChartGlobalCoord c (actual c i))
       (kmOverlapTopSections c (actual c i))) ∧
    (letI := kmChartOverlapGlobalScalar c (actual c i).rev
     IsLocalization.Away (kmChartGlobalCoord c (actual c i).rev)
       (kmOverlapTopSections c (actual c i).rev)) :=
  ⟨kmChartOverlap_globalSections_localizes c (actual c i),
    kmChartOverlap_globalSections_localizes c (actual c i).rev⟩

#print axioms kmChartOverlap_globalSections_localizes
#print axioms actual_twoChartOverlap_globalSections_localizes

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
end
