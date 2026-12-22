import D5ActualGlobalSectionGlueViaCompatibleCover
import D5ActualMarkedBasisFromChartProjections
import D5ActualMarkedScalarBasisGlueProjection
import D5ActualUnitInclusionFromGlobalSection

/-! Glue the actual chosen local generators of one line sheaf. Their
agreement is on literal intersections, and its section module really
localizes on the principal opens of the same chart. This builds both
inverse morphisms and retains all local unit readings. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {I : Type v} {A : I → CommRingCat.{u}}
variable (κ : ∀ a : I, Spec (A a) ⟶ X) [∀ a : I, IsOpenImmersion (κ a)]

structure NativeActualRankOneChartFrames (L : X.Modules) where
  coordinate : ∀ a : I, chartSections (κ a).opensRange L ≃ₗ[chartRing (κ a).opensRange]
    chartRing (κ a).opensRange
  agrees : TopCat.Presheaf.IsCompatible L.val.presheaf (fun a => (κ a).opensRange)
    (fun a => (coordinate a).symm (1 : chartRing (κ a).opensRange))
  localizes : ∀ b : Σ a : I, A a, NativeActualModuleLocalizes (κ b.1).opensRange
    (nativeActualAtlasBasicOpen κ b) (nativeActualChartBasicOpen_le (κ b.1) b.2)
    L (nativeActualAtlasBasicPowers κ b)

theorem nativeActualRankOneIso_of_compatibleChartFrames
    (cover : (⨆ a : I, (κ a).opensRange) = ⊤) (L : X.Modules)
    (F : NativeActualRankOneChartFrames κ L) :
    ∃ e : nativeStructureModule X ≅ L, ∀ a : I,
      e.hom.val.app (op (κ a).opensRange) (1 : chartRing (κ a).opensRange) =
        (F.coordinate a).symm (1 : chartRing (κ a).opensRange) := by
  let V := fun a : I => (κ a).opensRange
  let s : ∀ a, chartSections (V a) L := fun a => (F.coordinate a).symm 1
  obtain ⟨x, hx, _⟩ := nativeActualGlobalSection_existsUnique_of_chartRestrictions V cover L s F.agrees
  let j : nativeStructureModule X ⟶ L := nativeActualUnitInclusionOfSection L x
  have hRead (a : I) : j.val.app (op (κ a).opensRange) (1 : chartRing (κ a).opensRange) =
      (F.coordinate a).symm (1 : chartRing (κ a).opensRange) :=
    (nativeActualUnitInclusionOfSection_reads L x (V a)).trans (hx a)
  let q (a : I) := (F.coordinate a).toLinearMap
  have hOne (a : I) : q a (j.val.app (op (κ a).opensRange) (1 : chartRing (κ a).opensRange)) = 1 :=
    (congrArg (F.coordinate a) (hRead a)).trans ((F.coordinate a).apply_symm_apply 1)
  have hMark (a : I) (y : chartSections (κ a).opensRange L) :
      j.val.app (op (κ a).opensRange) (q a y) = evalLinear (κ a).opensRange L (𝟙 L) y := by
    let v : chartRing (κ a).opensRange →ₗ[chartRing (κ a).opensRange] chartSections (κ a).opensRange L :=
      (j.val.app (op (κ a).opensRange)).hom
    have hs : v = (F.coordinate a).symm.toLinearMap := LinearMap.ext_ring (hRead a)
    exact (LinearMap.congr_fun hs (q a y)).trans ((F.coordinate a).symm_apply_apply y)
  let B := NativeActualMarkedScalarBasis.fromActualChartProjections κ cover j (𝟙 L) q hOne hMark F.localizes
  exact ⟨{ hom := j
           inv := B.gluedProjection
           hom_inv_id := B.gluedProjection_split
           inv_hom_id := B.gluedProjection_mark }, hRead⟩

#print axioms nativeActualRankOneIso_of_compatibleChartFrames
end HigherReconstruction.D5ActualAffine
end
