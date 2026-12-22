import D5ActualBundleTransportEndEquiv
import D5ActualGlobalEndPush
import D5ActualContractionGammaHomNaturality

/-! Transport along the inverse of the given scheme isomorphism reads
global sections literally at the top open, including the actual
contraction scalar. No independent identification of the global
section module, or assumption on direct images, enters. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {R : CommRingCat.{u}}
variable (ε : X ≅ Y) (πX : X ⟶ Spec R) (πY : Y ⟶ Spec R)
variable (square : ε.inv ≫ πX = πY) (U : Y.Modules)
local notation "TX" => Functor.obj (nativeActualBundleTransportAlongIso ε) U
local notation "γX" => nativeActualContractionGammaHom πX
local notation "γY" => nativeActualContractionGammaHom πY

def nativeActualTransportGlobalSectionsLinear :
    letI := nativeActualGlobalSectionBaseModule γX TX
    letI := nativeActualGlobalSectionBaseModule γY U
    NativeActualGlobalSections TX ≃ₗ[R] NativeActualGlobalSections U := by
  letI := nativeActualGlobalSectionBaseModule γX TX
  letI := nativeActualGlobalSectionBaseModule γY U
  have sc : ε.inv ≫ πX = πY ≫ Spec.map (𝟙 R) := by
    rw [Spec.map_id, Category.comp_id]
    exact square
  refine
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := ?_ }
  intro r x
  change ε.inv.appTop.hom (γX r) • (show NativeActualGlobalSections U from x) =
    γY r • (show NativeActualGlobalSections U from x)
  have hr : ε.inv.appTop.hom (γX r) = γY r :=
    nativeActualContractionGammaHom_natural πX πY ε.inv (𝟙 R) sc r
  rw [hr]

theorem nativeActualTransportGlobalSectionsLinear_reads
    (x : NativeActualGlobalSections TX) :
    nativeActualTransportGlobalSectionsLinear ε πX πY square U x =
      (show NativeActualGlobalSections U from x) := rfl

theorem nativeActualTransportGlobalEndPush_reads (f : End U) (x : NativeActualGlobalSections TX) :
    nativeActualTransportGlobalSectionsLinear ε πX πY square U
      (nativeActualGlobalEndPush γX TX (nativeActualTransportEndEquiv ε U f) x) =
    nativeActualGlobalEndPush γY U f (nativeActualTransportGlobalSectionsLinear ε πX πY square U x) :=
  rfl

#print axioms nativeActualTransportGlobalSectionsLinear
#print axioms nativeActualTransportGlobalEndPush_reads
end HigherReconstruction.D5ActualAffine
end
