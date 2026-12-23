import Mathlib.AlgebraicGeometry.Modules.Sheaf
import HigherReconstruction.D5GeoCechSurface
import HigherReconstruction.D5GeoCompletedChartCoordinates

/-! Choose the singleton reads, rather than hypothesize a chart representation.
p is the actual structural morphism to the polynomial Ambient. No map from
the global End to the local End and no equality of two Γ-actions is input. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open AlgebraicGeometry CategoryTheory Opposite GenericDoubleRoot Singular Cech
universe u
set_option autoImplicit false
variable {K : Type u} [Field K] {X : Scheme.{u}}
variable (p : X ⟶ Spec (CommRingCat.of (Ambient K))) (U : X.Modules)

private def fromTop22 (W : X.Opensᵒᵖ) : op (⊤ : X.Opens) ⟶ W :=
  (homOfLE (show W.unop ≤ ⊤ from le_top)).op

private def coord22 (W : X.Opensᵒᵖ) : (Ambient K) →+* X.presheaf.obj W :=
  (X.presheaf.map (fromTop22 W)).hom.comp
    (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of (Ambient K))).inv.hom)

private theorem coord_res22 {W W' : X.Opensᵒᵖ} (u : W ⟶ W') (b : (Ambient K)) :
    (X.presheaf.map u).hom (coord22 p W b) = coord22 p W' b := by
  let a := p.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (Ambient K))).inv.hom b)
  change (X.presheaf.map (fromTop22 W) ≫ X.presheaf.map u).hom a =
    (X.presheaf.map (fromTop22 W')).hom a
  rw [← X.presheaf.map_comp, show fromTop22 W ≫ u = fromTop22 W' from Subsingleton.elim _ _]

private def scalarAt22 (W : X.Opensᵒᵖ) : (Ambient K) →+* CategoryTheory.End (U.val.obj W) :=
  let N : ModuleCat (X.presheaf.obj W) := U.val.obj W
  (algebraMap (X.presheaf.obj W) (CategoryTheory.End N)).comp (coord22 p W)

private theorem scalarAt_apply22 (W : X.Opensᵒᵖ) (b : (Ambient K)) (w : U.val.obj W) :
    (scalarAt22 p U W b).asHom.hom w = (coord22 p W b) • w := by
  let N : ModuleCat (X.presheaf.obj W) := U.val.obj W
  calc
    _ = ((coord22 p W b • (1 : CategoryTheory.End N)).asHom).hom w :=
      congrArg (fun a : CategoryTheory.End N => a.asHom.hom w)
        (Algebra.algebraMap_eq_smul_one (coord22 p W b))
    _ = _ := rfl

private theorem scalarAt_comm22 (W : X.Opensᵒᵖ) (b : (Ambient K)) (h : CategoryTheory.End (U.val.obj W)) :
    scalarAt22 p U W b * h = h * scalarAt22 p U W b := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  change (scalarAt22 p U W b).asHom.hom (h.asHom.hom w) =
    h.asHom.hom ((scalarAt22 p U W b).asHom.hom w)
  simp only [scalarAt_apply22]
  exact (h.asHom.hom.map_smul (coord22 p W b) w).symm

private def scalarSheaf22 (b : (Ambient K)) : CategoryTheory.End U :=
  CategoryTheory.End.of ⟨{
    app := fun W => (scalarAt22 p U W b).asHom
    naturality := by
      intro W W' g
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      change (scalarAt22 p U W' b).asHom.hom (U.val.map g w) =
        U.val.map g ((scalarAt22 p U W b).asHom.hom w)
      rw [scalarAt_apply22, scalarAt_apply22, PresheafOfModules.map_smul]
      exact congrArg (fun r : X.ringCatSheaf.val.obj W' => r • (U.val.map g w : U.val.obj W'))
        (coord_res22 p g b).symm }⟩

private theorem sheafAppsExt22 {g h : CategoryTheory.End U}
    (e : ∀ W, g.asHom.val.app W = h.asHom.val.app W) : g = h := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.Hom.ext
  exact funext e

private def scalarSheafRing22 : (Ambient K) →+* CategoryTheory.End U where
  toFun := scalarSheaf22 p U
  map_one' := sheafAppsExt22 U (fun W => (scalarAt22 p U W).map_one)
  map_mul' x y := sheafAppsExt22 U (fun W => (scalarAt22 p U W).map_mul x y)
  map_zero' := sheafAppsExt22 U (fun W => (scalarAt22 p U W).map_zero)
  map_add' x y := sheafAppsExt22 U (fun W => (scalarAt22 p U W).map_add x y)

/-- Ambient acts through the actual map p, on the whole sheaf. -/
abbrev originalGeometricEndAmbient22 : Algebra (Ambient K) (CategoryTheory.End U) :=
  (scalarSheafRing22 p U).toAlgebra' (fun b h => sheafAppsExt22 U
    (fun W => scalarAt_comm22 p U W b (CategoryTheory.End.of (h.asHom.val.app W))))

/-- The same structural action restricted to one intersection, not chosen
from the centre of an unrelated chart representation. -/
abbrev originalGeometricLocalEndAmbient22 (W : X.Opensᵒᵖ) :
    Algebra (Ambient K) (CategoryTheory.End (U.val.obj W)) :=
  (scalarAt22 p U W).toAlgebra' (scalarAt_comm22 p U W)

/-- Native Ambient-linear restriction from the original global endomorphism
algebra on every intersection. Its value and the underlying sheaf map agree
definitionally. In particular no hypothesized source-to-chart i occurs. -/
def originalSheafStructuralRead22 (W : X.Opensᵒᵖ) :
    letI := originalGeometricEndAmbient22 p U
    letI := originalGeometricLocalEndAmbient22 p U W
    CategoryTheory.End U →ₐ[(Ambient K)] CategoryTheory.End (U.val.obj W) := by
  letI := originalGeometricEndAmbient22 p U
  letI := originalGeometricLocalEndAmbient22 p U W
  exact { toFun := fun h => CategoryTheory.End.of (h.asHom.val.app W)
          map_one' := rfl, map_mul' := fun _ _ => rfl
          map_zero' := rfl, map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl }

/-- The chosen map into the literal Slots used in surface_of_cover. -/
def originalPhysicalSurfaceAugment22 {m : ℕ} (V : Fin m → X.Opens) :
    let E := fun J : Finset (Fin m) => CategoryTheory.End (U.val.obj (op (J.inf V)))
    letI := originalGeometricEndAmbient22 p U
    letI : ∀ J, Algebra (Ambient K) (E J) := fun J => originalGeometricLocalEndAmbient22 p U (op (J.inf V))
    CategoryTheory.End U →ₐ[(Ambient K)] Cech.Slots E 0 := by
  let E := fun J : Finset (Fin m) => CategoryTheory.End (U.val.obj (op (J.inf V)))
  letI := originalGeometricEndAmbient22 p U
  letI : ∀ J, Algebra (Ambient K) (E J) := fun J => originalGeometricLocalEndAmbient22 p U (op (J.inf V))
  exact Cech.augmentationAlg E (fun I => originalSheafStructuralRead22 p U (op (I.val.inf V)))

#print axioms originalSheafStructuralRead22
#print axioms originalPhysicalSurfaceAugment22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
