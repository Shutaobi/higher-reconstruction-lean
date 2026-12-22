import D5ActualRelativeSectionUnitUniversal
import D5ActualUnitSectionReads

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
    change (g.app W).hom (r * x) = (g.app W).hom r * (g.app W).hom x
    exact map_mul _ _ _

theorem nativeActualRelativeStructureUnit_app (g : Y ⟶ X) (W : X.Opens) (r : chartRing W) :
    (nativeActualRelativeStructureUnit g).nat.app (op W) r = (g.app W).hom r := rfl

namespace NativeActualRelativeSectionUnit
variable {M : Y.Modules}
variable (ξ : NativeActualRelativeSectionUnit g (nativeStructureModule X) M)

def nativeRelativeUnitTopLe (g : Y ⟶ X) : (⊤ : Y.Opens) ≤ g ⁻¹ᵁ (⊤ : X.Opens) :=
  fun _ _ => trivial

def pulledUnitSection : chartSections (⊤ : Y.Opens) M :=
  nativeActualSectionsRestriction (g ⁻¹ᵁ (⊤ : X.Opens)) ⊤ (nativeRelativeUnitTopLe g) M
    (ξ.nat.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens)))

theorem pulledUnitSection_restrict (W : X.Opens) :
    nativeActualSectionsRestriction (⊤ : Y.Opens) (g ⁻¹ᵁ W) le_top M ξ.pulledUnitSection =
      ξ.nat.app (op W) (1 : chartRing W) := by
  let W₀ : X.Opens := ⊤
  let V₀ := g ⁻¹ᵁ W₀
  let V := g ⁻¹ᵁ W
  let h : V ≤ V₀ := le_trans le_top (nativeRelativeUnitTopLe g)
  let j : op W₀ ⟶ op W := (homOfLE le_top).op
  let x : chartSections V₀ M := ξ.nat.app (op W₀) (1 : chartRing W₀)
  have hn := congrArg (fun f => f (1 : chartRing W₀)) (ξ.nat.naturality j)
  have hj : ((TopologicalSpace.Opens.map g.base).op).map j = (homOfLE h).op :=
    Subsingleton.elim _ _
  change ξ.nat.app (op W) (nativeActualSectionsRestriction W₀ W le_top (nativeStructureModule X)
    (1 : chartRing W₀)) =
      M.val.presheaf.map (((TopologicalSpace.Opens.map g.base).op).map j) x at hn
  rw [nativeStructureModule_unit_restrict, hj] at hn
  change ξ.nat.app (op W) (1 : chartRing W) =
    nativeActualSectionsRestriction V₀ V h M x at hn
  change nativeActualSectionsRestriction (⊤ : Y.Opens) V le_top M
    (nativeActualSectionsRestriction V₀ ⊤ (nativeRelativeUnitTopLe g) M x) = _
  exact (nativeActualSectionsRestriction_comp_apply V₀ ⊤ V (nativeRelativeUnitTopLe g) le_top M x).symm.trans hn.symm

def pulledUnitInclusion : nativeStructureModule Y ⟶ M :=
  nativeActualUnitInclusionOfSection M ξ.pulledUnitSection

theorem pulledUnitInclusion_reads (W : X.Opens) (r : chartRing W) :
    ξ.pulledUnitInclusion.val.app (op (g ⁻¹ᵁ W)) ((g.app W).hom r) = ξ.nat.app (op W) r := by
  have hs := ξ.smul_app W r (1 : chartRing W)
  change ξ.nat.app (op W) (r * 1) = (g.app W).hom r • ξ.nat.app (op W) (1 : chartRing W) at hs
  rw [mul_one] at hs
  unfold pulledUnitInclusion
  rw [nativeActualUnitInclusionOfSection_app_scalar, ξ.pulledUnitSection_restrict]
  exact hs.symm

end NativeActualRelativeSectionUnit

theorem nativeActualRelativeStructureUnit_isCanonical (g : Y ⟶ X) :
    (nativeActualRelativeStructureUnit g).IsCanonicalPullbackUnit := by
  intro M
  constructor
  · intro f k h
    apply nativeActualUnitArrow_eq_of_globalUnit M
    let W : X.Opens := ⊤
    have r := congrArg (fun η : NativeActualRelativeSectionUnit g (nativeStructureModule X) M =>
      η.nat.app (op W) (1 : chartRing W)) h
    change f.val.app (op (g ⁻¹ᵁ W)) ((g.app W).hom (1 : chartRing W)) =
      k.val.app (op (g ⁻¹ᵁ W)) ((g.app W).hom (1 : chartRing W)) at r
    rw [map_one] at r
    have ht : g ⁻¹ᵁ W = (⊤ : Y.Opens) :=
      le_antisymm le_top (NativeActualRelativeSectionUnit.nativeRelativeUnitTopLe g)
    simpa only [ht] using r
  · intro ξ
    refine ⟨ξ.pulledUnitInclusion, ?_⟩
    apply NativeActualRelativeSectionUnit.eq_of_nat
    ext W r
    exact ξ.pulledUnitInclusion_reads W.unop r

#print axioms nativeActualRelativeStructureUnit_app
#print axioms NativeActualRelativeSectionUnit.pulledUnitInclusion_reads
#print axioms nativeActualRelativeStructureUnit_isCanonical
end HigherReconstruction.D5ActualAffine
end
