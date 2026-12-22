import D5ActualDualLocalizesEvaluationPairing
import D5ActualDualBundleMarkedChartEnd

/-! The End/opposite switch for the actual chosen bundle and its
actual dual commutes with a true localized face. It uses their
genuine paired evaluation on that face and the two specified
section maps, not independent arbitrary local identifications. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {U W : X.Opens} {T N : X.Modules}

theorem nativeActualDualChartEnd_commutes_face
    (h : W ≤ U) (ST SN : Submonoid (X.presheaf.obj (op U)))
    (ringT : NativeActualRingLocalizes U W h ST)
    (ringN : NativeActualRingLocalizes U W h SN)
    (modT : NativeActualModuleLocalizes U W h T ST)
    (modN : NativeActualModuleLocalizes U W h N SN)
    (rT : NativeActualEndLocalization U W h T ST)
    (rN : NativeActualEndLocalization U W h N SN)
    [Module.IsReflexive (X.presheaf.obj (op U)) (chartSections U T)]
    [Module.IsReflexive (X.presheaf.obj (op W)) (chartSections W T)]
    (dU : NativeActualChartDualFrame U N T) (dW : NativeActualChartDualFrame W N T)
    (e : ∀ (y : chartSections U N) (x : chartSections U T),
      dW (nativeActualSectionsRestriction U W h N y) (nativeActualSectionsRestriction U W h T x) =
        (X.presheaf.map (homOfLE h).op).hom (dU y x))
    (f : NativeActualEndOnOpen T U) :
    rN.map (nativeActualDualChartEnd U dU (MulOpposite.op f)) =
      nativeActualDualChartEnd W dW (MulOpposite.op (rT.map f)) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let A : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra R A := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : IsLocalization ST A := ringT
  letI : IsLocalization SN A := ringN
  letI : Module R (chartSections W T) := nativeActualSectionModule U W h T
  letI : Module R (chartSections W N) := nativeActualSectionModule U W h N
  letI : IsScalarTower R A (chartSections W T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower R A (chartSections W N) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let iT : chartSections U T →ₗ[R] chartSections W T := nativeActualSectionsRestriction U W h T
  let iN : chartSections U N →ₗ[R] chartSections W N := nativeActualSectionsRestriction U W h N
  letI : IsLocalizedModule ST iT := modT
  letI : IsLocalizedModule SN iN := modN
  let f' := rT.map f
  let g := nativeActualDualChartEnd U dU (MulOpposite.op f)
  let g' := rN.map g
  have gread (y : chartSections U N) (x : chartSections U T) :
      dU (g y) x = dU y (f x) :=
    LinearMap.congr_fun (nativeActualDualChartEnd_reads U dU f y) x
  apply LinearMap.ext
  intro y
  apply dW.injective
  apply LinearMap.ext
  intro x
  calc
    _ = dW y (f' x) :=
      actualTransposeEvaluation_of_localizedFaces (R := R) (A := A) ST SN iT iN
        (fun s => IsLocalization.map_units A s) (fun s => IsLocalization.map_units A s)
        dU.toLinearMap dW.toLinearMap f f' g g' (fun x => (rT.reads f x).symm)
        (fun z => (rN.reads g z).symm) e gread y x
    _ = _ := (LinearMap.congr_fun (nativeActualDualChartEnd_reads W dW f' y) x).symm

#print axioms nativeActualDualChartEnd_commutes_face
end HigherReconstruction.D5ActualAffine
end
