import HigherReconstruction.HR67SameFNativeFiniteAffineReindex
import HigherReconstruction.HR67SameFOriginalOpenChartToBase

/-! Normalize each original finite affine chart to Spec Γ(X,U) using its
actual open-immersion range. The universe-zero cover is copied from the
same finite subcover, not supplied as geometric input. Its map to the
base is the chart restriction of the original f. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
variable (X : Scheme.{u}) [CompactSpace X]

abbrev nativeSameFFiniteAffineOpen (a : Fin (nativeSameFFiniteAffineSize X)) : X.Opens :=
  (nativeSameFFiniteAffineOldIncl X a).opensRange

def nativeSameFFiniteAffineRangeIso (a : Fin (nativeSameFFiniteAffineSize X)) :
    Spec (nativeSameFFiniteAffineRing X a) ≅ (nativeSameFFiniteAffineOpen X a : Scheme) := by
  letI := nativeSameFFiniteAffineOldIncl_open X a
  exact (nativeSameFFiniteAffineOldIncl X a).isoOpensRange

theorem nativeSameFFiniteAffineRangeIso_reads (a : Fin (nativeSameFFiniteAffineSize X)) :
    (nativeSameFFiniteAffineRangeIso X a).hom ≫ (nativeSameFFiniteAffineOpen X a).ι =
      nativeSameFFiniteAffineOldIncl X a := by
  letI := nativeSameFFiniteAffineOldIncl_open X a
  exact (nativeSameFFiniteAffineOldIncl X a).isoOpensRange_hom_ι

def nativeSameFFiniteGammaAffineChartIso (a : Fin (nativeSameFFiniteAffineSize X)) :
    Spec (Γ(X, nativeSameFFiniteAffineOpen X a)) ≅ Spec (nativeSameFFiniteAffineRing X a) := by
  let c := nativeSameFOpenChartSectionIso (nativeSameFFiniteAffineOpen X a)
    (nativeSameFFiniteAffineRangeIso X a)
  exact
    { hom := Spec.map c.inv
      inv := Spec.map c.hom
      hom_inv_id := by rw [← Spec.map_comp, c.hom_inv_id, Spec.map_id]
      inv_hom_id := by rw [← Spec.map_comp, c.inv_hom_id, Spec.map_id] }

abbrev nativeSameFFiniteGammaAffineIncl (a : Fin (nativeSameFFiniteAffineSize X)) :
    Spec (Γ(X, nativeSameFFiniteAffineOpen X a)) ⟶ X :=
  nativeSameFOpenSpecGammaIncl (nativeSameFFiniteAffineOpen X a)
    (nativeSameFFiniteAffineRangeIso X a)

theorem nativeSameFFiniteGammaAffineIncl_reads (a : Fin (nativeSameFFiniteAffineSize X)) :
    nativeSameFFiniteGammaAffineIncl X a =
      (nativeSameFFiniteGammaAffineChartIso X a).hom ≫ nativeSameFFiniteAffineOldIncl X a :=
  congrArg (fun g : Spec (nativeSameFFiniteAffineRing X a) ⟶ X =>
    (nativeSameFFiniteGammaAffineChartIso X a).hom ≫ g)
    (nativeSameFFiniteAffineRangeIso_reads X a)

def nativeSameFFiniteGammaAffineCover : Scheme.OpenCover.{0} X :=
  Scheme.Cover.copy (nativeSameFFiniteAffineSubcover X)
    (Fin (nativeSameFFiniteAffineSize X))
    (fun a => Spec (Γ(X, nativeSameFFiniteAffineOpen X a)))
    (nativeSameFFiniteGammaAffineIncl X) (nativeSameFFiniteAffineNumbering X)
    (nativeSameFFiniteGammaAffineChartIso X) (nativeSameFFiniteGammaAffineIncl_reads X)

theorem nativeSameFFiniteGammaAffineCover_toBase {R : CommRingCat.{u}}
    (f : X ⟶ Spec R) (a : Fin (nativeSameFFiniteAffineSize X)) :
    (nativeSameFFiniteGammaAffineCover X).f a ≫ f =
      Spec.map (nativeSameFOpenChartScalarCat f (nativeSameFFiniteAffineOpen X a)) :=
  nativeSameFOpenSpecGammaIncl_toBase f (nativeSameFFiniteAffineOpen X a)
    (nativeSameFFiniteAffineRangeIso X a)

#print axioms nativeSameFFiniteAffineRangeIso_reads
#print axioms nativeSameFFiniteGammaAffineIncl_reads
#print axioms nativeSameFFiniteGammaAffineCover
#print axioms nativeSameFFiniteGammaAffineCover_toBase
end HigherReconstruction.D5ActualAffine
end
