import D5ActualLocalizedScalarMap
import D5ActualMarkedUnitSplitSheafReadback

/-! The actual marked scalar relation descends to a smaller genuine open
under localization. In particular a correctly transported marked
projection on an affine chart provides the verified data on its whole
principal-open basis, using the same T, j and e. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules}
variable (U W : X.Opens) (h : W ≤ U) (S : Submonoid (X.presheaf.obj (op U)))
variable (rLoc : NativeActualRingLocalizes U W h S) (mLoc : NativeActualModuleLocalizes U W h T S)
variable (j : nativeStructureModule X ⟶ T) (p : chartSections U T →ₗ[X.presheaf.obj (op U)] X.presheaf.obj (op U))

theorem nativeActualScalarMap_localize_split
    (atOne : p (j.val.app (op U) (1 : chartRing U)) = 1) (a : chartRing W) :
    nativeActualScalarMap_localize T U W h S rLoc mLoc p (j.val.app (op W) a) = a := by
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  let jW : D →ₗ[D] chartSections W T := (j.val.app (op W)).hom
  let q : chartSections W T →ₗ[D] D := nativeActualScalarMap_localize T U W h S rLoc mLoc p
  let b : D := a
  have one : q (jW (1 : D)) = 1 := by
    change nativeActualScalarMap_localize T U W h S rLoc mLoc p (j.val.app (op W) (1 : chartRing W)) = 1
    rw [← originalUnitInclusion_restrict j U W h, nativeActualScalarMap_localize_reads, atOne, map_one]
  change q (jW b) = b
  calc
    _ = q (jW (b * (1 : D))) := by rw [mul_one]
    _ = b • q (jW (1 : D)) :=
      (congrArg q (jW.map_smul b (1 : D))).trans (q.map_smul b (jW (1 : D)))
    _ = _ := by rw [one, smul_eq_mul, mul_one]

theorem nativeActualScalarMap_localize_mark
    (e : End T) (atU : ∀ x : chartSections U T, j.val.app (op U) (p x) = evalLinear U T e x)
    (y : chartSections W T) :
    j.val.app (op W) (nativeActualScalarMap_localize T U W h S rLoc mLoc p y) = evalLinear W T e y := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra R D := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : Module R (chartSections W T) := nativeActualSectionModule U W h T
  letI : IsScalarTower R D (chartSections W T) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let jW : D →ₗ[D] chartSections W T := (j.val.app (op W)).hom
  let q := nativeActualScalarMap_localize T U W h S rLoc mLoc p
  have base := nativeActualSections_baseChange_ofLocalization T U W h S rLoc mLoc
  have same : jW.comp q = evalLinear W T e := by
    refine base.algHom_ext _ _ ?_
    intro x
    change j.val.app (op W) (nativeActualScalarMap_localize T U W h S rLoc mLoc p
        (nativeActualSectionsRestriction U W h T x)) =
      evalLinear W T e (nativeActualSectionsRestriction U W h T x)
    rw [nativeActualScalarMap_localize_reads]
    calc
      _ = T.val.map (homOfLE h).op (j.val.app (op U) (p x)) :=
        PresheafOfModules.naturality_apply j.val (homOfLE h).op (p x)
      _ = T.val.map (homOfLE h).op (evalLinear U T e x) :=
        congrArg (fun z : chartSections U T => T.val.map (homOfLE h).op z) (atU x)
      _ = _ := (evalLinear_restrict U W h T e x).symm
  exact LinearMap.congr_fun same y

#print axioms nativeActualScalarMap_localize_split
#print axioms nativeActualScalarMap_localize_mark
end HigherReconstruction.D5ActualAffine
end
