import D5ActualRelativeSectionUnitUniversal
import D5ActualRelativePullbackUnitInclusion

/-! The native relative section unit of the structure sheaf uses
the actual scheme scalar map. Any semilinear section unit with
structure sheaf source has its own forced lift of the global one. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X}

def nativeActualRelativeStructureUnit (g : Y ⟶ X) :
    NativeActualRelativeSectionUnit g (nativeStructureModule X) (nativeStructureModule Y) where
  nat :=
    { app := fun W => AddCommGrpCat.ofHom (g.app W.unop).hom.toAddMonoidHom
      naturality := by
        intro W V f
        ext x
        change (g.app V.unop).hom ((X.presheaf.map f).hom x) =
          (Y.presheaf.map ((TopologicalSpace.Opens.map g.base).op.map f)).hom ((g.app W.unop).hom x)
        exact DFunLike.congr_fun (congrArg (fun k => k.hom) (g.naturality f)) x }
  smul_app W r x := by
    let r₀ : chartRing W := r
    let x₀ : chartRing W := x
    let f : chartRing W →+* chartRing (g ⁻¹ᵁ W) := (g.app W).hom
    change f (r₀ * x₀) = f r₀ * f x₀
    exact map_mul f r₀ x₀

theorem nativeActualRelativeStructureUnit_app (g : Y ⟶ X) (W : X.Opens) (r : chartRing W) :
    (nativeActualRelativeStructureUnit g).nat.app (op W) r = (g.app W).hom r := rfl

theorem nativeActualRelativeStructureUnit_isCanonical (g : Y ⟶ X) :
    (nativeActualRelativeStructureUnit g).IsCanonicalPullbackUnit := by
  intro M
  constructor
  · intro f k h
    apply nativeActualUnitArrow_eq_of_globalUnit M
    have r := congrArg (fun η : NativeActualRelativeSectionUnit g (nativeStructureModule X) M =>
      η.nat.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens))) h
    change f.val.app (op (⊤ : Y.Opens)) (g.appTop.hom (1 : chartRing (⊤ : X.Opens))) =
      k.val.app (op (⊤ : Y.Opens)) (g.appTop.hom (1 : chartRing (⊤ : X.Opens))) at r
    rw [map_one] at r
    exact r
  · intro ξ
    refine ⟨ξ.pulledUnitInclusion (𝟙 (nativeStructureModule X)), ?_⟩
    apply NativeActualRelativeSectionUnit.eq_of_nat
    ext W r
    exact ξ.pulledUnitInclusion_reads (𝟙 (nativeStructureModule X)) W.unop r

#print axioms nativeActualRelativeStructureUnit_app
#print axioms nativeActualRelativeStructureUnit_isCanonical
end HigherReconstruction.D5ActualAffine
end
