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

theorem kmChartOverlap_globalSections_localizes (c : K) (d : Side (Local.BaseRing c)) :
    letI := kmChartOverlapGlobalScalar c d
    IsLocalization.Away (kmChartGlobalCoord c d) (kmOverlapTopSections c d) := by
  let A := chartRing c d
  let B := overlapRing c d
  let P := kmChartTopSections c d
  let Q := kmOverlapTopSections c d
  let a : A := coord d
  let eA : A ≃+* P := (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
  let eB : B ≃+* Q := (Scheme.ΓSpecIso B).symm.commRingCatIsoToRingEquiv
  let r : P ⟶ Q := (overlapToChart c d).appTop
  letI : Algebra A Q := (eB.toRingHom.comp (algebraMap A B)).toAlgebra
  haveI : IsLocalization.Away a Q :=
    (IsLocalization.isLocalization_iff_of_ringEquiv (Submonoid.powers a) eB).mp
      (inferInstance : IsLocalization.Away a B)
  have hsquare (x : A) : algebraMap A Q x = r (eA x) := by
    change ((toOverlap c d) ≫ (Scheme.ΓSpecIso B).inv) x = _
    exact congrArg (fun g : A ⟶ Q => g x)
      (Scheme.ΓSpecIso_inv_naturality (toOverlap c d))
  have hmap : (algebraMap A Q).comp eA.symm.toRingHom = r.hom := by
    apply RingHom.ext
    intro x
    change algebraMap A Q (eA.symm x) = r x
    simpa only [eA.apply_symm_apply] using hsquare (eA.symm x)
  have halg : ((algebraMap A Q).comp eA.symm.toRingHom).toAlgebra =
      kmChartOverlapGlobalScalar c d :=
    congrArg (fun g : P →+* Q => g.toAlgebra) hmap
  have hloc := IsLocalization.isLocalization_of_base_ringEquiv (Submonoid.powers a) Q eA
  letI : Algebra P Q := kmChartOverlapGlobalScalar c d
  change IsLocalization.Away (eA a) Q
  simpa only [Submonoid.map_powers, halg, IsLocalization.Away] using hloc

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
