import D5ActualSectionsEndQCLocalization
import D5ActualUnitInclusionFromGlobalSection
import HigherReconstruction.D5GeoMcKayDualMark

/-! Local comparison of the original chosen bundle and its actual
dual, with the marked unit. The coordinates of the supplied dual
are explicit; the comparison is not a claim that the two bundles
are isomorphic or that either arbitrary bundle is tautological. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
variable {X : Scheme.{u}} (U : X.Opens) {T N : X.Modules}

abbrev NativeActualChartDualFrame (N T : X.Modules) :=
  chartSections U N ≃ₗ[X.presheaf.obj (op U)]
    Module.Dual (X.presheaf.obj (op U)) (chartSections U T)

private def conjugateActualEnd {R M D : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup D] [Module R D] (e : M ≃ₗ[R] D) :
    Module.End R M ≃ₐ[R] Module.End R D :=
  AlgEquiv.ofRingEquiv (f := e.conjRingEquiv) (fun a => LinearMap.ext fun x => by
    change e (a • e.symm x) = a • x
    exact (e.map_smul a _).trans (congrArg (fun y => a • y) (e.apply_symm_apply x)))

variable [Module.IsReflexive (X.presheaf.obj (op U)) (chartSections U T)]
variable (d : NativeActualChartDualFrame U N T)

def nativeActualDualChartEnd :
    (NativeActualEndOnOpen T U)ᵐᵒᵖ ≃ₐ[X.presheaf.obj (op U)] NativeActualEndOnOpen N U :=
  dualEnd.trans (conjugateActualEnd d.symm)

theorem nativeActualDualChartEnd_reads (f : NativeActualEndOnOpen T U) (x : chartSections U N) :
    d (nativeActualDualChartEnd U d (MulOpposite.op f) x) = (d x).comp f :=
  d.apply_symm_apply ((d x).comp f)

abbrev nativeActualUnitInclusionAtChart {M : X.Modules} (j : nativeStructureModule X ⟶ M) :
    (X.presheaf.obj (op U)) →ₗ[X.presheaf.obj (op U)] chartSections U M :=
  (j.val.app (op U)).hom

abbrev nativeActualUnitProjectionAtChart {M : X.Modules} (p : M ⟶ nativeStructureModule X) :
    chartSections U M →ₗ[X.presheaf.obj (op U)] (X.presheaf.obj (op U)) :=
  (p.val.app (op U)).hom

theorem nativeActualDualChartEnd_reads_marked_O
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (j' : nativeStructureModule X ⟶ N) (p' : N ⟶ nativeStructureModule X)
    (hj : ∀ r : X.presheaf.obj (op U), d (nativeActualUnitInclusionAtChart U j' r) =
      (nativeActualUnitProjectionAtChart U p).dualMap ((dualUnit (S := X.presheaf.obj (op U))).symm r))
    (hp : ∀ x : chartSections U N, nativeActualUnitProjectionAtChart U p' x =
      (dualUnit (S := X.presheaf.obj (op U))) ((nativeActualUnitInclusionAtChart U j).dualMap (d x))) :
    nativeActualDualChartEnd U d (MulOpposite.op (evalLinear U T (p ≫ j))) =
      evalLinear U N (p' ≫ j') := by
  apply LinearMap.ext
  intro x
  apply d.injective
  rw [nativeActualDualChartEnd_reads]
  let J := nativeActualUnitInclusionAtChart U j
  let P := nativeActualUnitProjectionAtChart U p
  let J' := nativeActualUnitInclusionAtChart U j'
  let P' := nativeActualUnitProjectionAtChart U p'
  let e := dualUnit (S := X.presheaf.obj (op U))
  have h := LinearMap.congr_fun (dualEnd_free J P) (d x)
  change (d x).comp (J.comp P) = P.dualMap (e.symm (e (J.dualMap (d x)))) at h
  change (d x).comp (J.comp P) = d (J' (P' x))
  exact h.trans ((congrArg (fun r => P.dualMap (e.symm r)) (hp x).symm).trans
    (hj (P' x)).symm)

#print axioms nativeActualDualChartEnd_reads
#print axioms nativeActualDualChartEnd_reads_marked_O
end HigherReconstruction.D5ActualAffine
end
