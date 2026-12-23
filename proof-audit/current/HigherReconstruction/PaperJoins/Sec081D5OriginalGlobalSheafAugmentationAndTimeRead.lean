import Mathlib.AlgebraicGeometry.Modules.Sheaf
import HigherReconstruction.D5GeoCechFiniteCover
import HigherReconstruction.HADisk

/- Physical section augmentation and Cartier value before invoking any
recognition of the algebraic Cartan presentation. This uses X.Modules itself,
not an independently chosen map to an endomorphism ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open AlgebraicGeometry CategoryTheory Opposite
open GenericDoubleRoot Singular
open scoped TensorProduct
universe u
set_option autoImplicit false

variable {X : Scheme.{u}} {m : ℕ} (V : Fin m → X.Opens) (U : X.Modules)

/-- Evaluate the one global ENDOMORPHISM OF THE SHEAF on each original
singleton, using precisely the native cardinality-one cover index. -/
def originalGlobalSheafAugmentation22 :
    CategoryTheory.End U →+* ((I : Cech.Intersection m 0) →
      CategoryTheory.End (U.val.obj (op (I.val.inf V)))) where
  toFun h I := CategoryTheory.End.of (h.asHom.val.app (op (I.val.inf V)))
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- For each actual split summand: no derived or post-chosen projector. -/
theorem originalGlobalSheafAugmentation_mark22 {N : X.Modules}
    (j : N ⟶ U) (p : U ⟶ N) (I : Cech.Intersection m 0) :
    originalGlobalSheafAugmentation22 V U (CategoryTheory.End.of (p ≫ j)) I =
      CategoryTheory.End.of
        (p.val.app (op (I.val.inf V)) ≫ j.val.app (op (I.val.inf V))) := rfl

variable {U} {U₂ : X.Modules}
  (j₀ : SheafOfModules.unit X.ringCatSheaf ⟶ U) (p₂ : U ⟶ U₂)

/-- A section in the actual sheaf sense on ALL opens. -/
def originalGlobalDirectedSection22 (h : CategoryTheory.End U) : U₂.sections :=
  U₂.unitHomEquiv (j₀ ≫ h.asHom ≫ p₂)

/-- The formal global-to-chart equality, using the genuine section functor. -/
theorem originalGlobalDirectedSection_aug22
    (h : CategoryTheory.End U) (I : Cech.Intersection m 0) :
    (originalGlobalDirectedSection22 j₀ p₂ h).val (op (I.val.inf V)) =
      (p₂.val.app (op (I.val.inf V))).hom
        (((originalGlobalSheafAugmentation22 V U h I).asHom).hom
          ((j₀.val.app (op (I.val.inf V))).hom (1 : X.ringCatSheaf.val.obj (op (I.val.inf V))))) :=
  rfl

variable {K : Type u} [Field K] (c : K)
  (f : X ⟶ Spec (CommRingCat.of (Local.BaseRing c)))

/-- The actual Cartier parameter in the physical chart, pulled from f.
This is not an unspecified equation or a second 3-fold. -/
def originalGeometricChartTime22 (W : X.Opens) : X.presheaf.obj (op W) :=
  (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom
    (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (Local.BaseRing c))).inv.hom (Local.time c)))

abbrev OriginalGeometricChartFibre22 (W : X.Opens) :=
  (X.presheaf.obj (op W)) ⧸ Ideal.span {originalGeometricChartTime22 c f W}

/-- The value of the original geometric restriction on every affine
singleton of X, in the LITERAL quotient chart module. No q as input. -/
theorem originalDirectedCartierChartRead22 (h : CategoryTheory.End U)
    (I : Cech.Intersection m 0) :
    let W := I.val.inf V
    let N : ModuleCat (X.presheaf.obj (op W)) := U₂.val.obj (op W)
    letI : Module (X.presheaf.obj (op W)) N.carrier := N.isModule
    let red := fun z : N.carrier =>
      (1 : OriginalGeometricChartFibre22 c f W) ⊗ₜ[X.presheaf.obj (op W)] z
    red ((originalGlobalDirectedSection22 j₀ p₂ h).val (op W)) =
      red ((p₂.val.app (op W)).hom
        (((originalGlobalSheafAugmentation22 V U h I).asHom).hom
          ((j₀.val.app (op W)).hom (1 : X.ringCatSheaf.val.obj (op W))))) := by
  let W := I.val.inf V
  let N : ModuleCat (X.presheaf.obj (op W)) := U₂.val.obj (op W)
  letI : Module (X.presheaf.obj (op W)) N.carrier := N.isModule
  let red := fun z : N.carrier =>
    (1 : OriginalGeometricChartFibre22 c f W) ⊗ₜ[X.presheaf.obj (op W)] z
  exact congrArg red (originalGlobalDirectedSection_aug22 V j₀ p₂ h I)

#print axioms originalGlobalSheafAugmentation22
#print axioms originalGlobalSheafAugmentation_mark22
#print axioms originalGlobalDirectedSection_aug22
#print axioms originalDirectedCartierChartRead22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
