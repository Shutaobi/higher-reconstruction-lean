import D5ActualContractionTopSectionsRestrictBase
import D5ActualGlobalEndPush
import D5ActualFinitePresentedEndPushLocalization

/-! Glue the finite-presentation End-localization proof to the same
actual Γ(T) restriction and the actual sheaf End evaluation on a cut.
The geometric hypotheses still refer to these actual maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}

theorem nativeActualContractionOpenEnd_reads_global_push
    (π : X ⟶ Spec R) (W : X.Opens) (T : X.Modules) (f : End T)
    (x : NativeActualGlobalSections T) :
    evalLinear W T f (nativeActualContractionTopSectionRestrict π W T x) =
      nativeActualContractionTopSectionRestrict π W T
        (nativeActualGlobalEndPush (nativeActualContractionGammaHom π) T f x) := by
  change evalLinear W T f (nativeActualSectionsRestriction ⊤ W le_top T x) =
    nativeActualSectionsRestriction ⊤ W le_top T (evalLinear ⊤ T f x)
  exact evalLinear_restrict ⊤ W le_top T f x

theorem nativeActualContractionEndPush_bijective_on_localized_open
    (π : X ⟶ Spec R) (W : X.Opens) (T : X.Modules) (S : Submonoid R)
    (ringLoc :
      let A : CommRingCat.{u} := X.presheaf.obj (op W)
      letI : Algebra R A := (show R →+* A from
        nativeActualOpenBaseScalar (nativeActualContractionGammaHom π) W).toAlgebra
      IsLocalization S A)
    (fp :
      letI : Module R (NativeActualGlobalSections T) :=
        nativeActualGlobalSectionBaseModule (nativeActualContractionGammaHom π) T
      Module.FinitePresentation R (NativeActualGlobalSections T))
    (sLoc :
      letI : Module R (NativeActualGlobalSections T) :=
        nativeActualGlobalSectionBaseModule (nativeActualContractionGammaHom π) T
      letI : Module R (chartSections W T) := nativeActualContractionSectionModule π W T
      IsLocalizedModule S (nativeActualContractionTopSectionRestrict π W T))
    (endLoc :
      let a := nativeActualContractionGammaHom π
      letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
      letI : Algebra R (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseAlgebra a W T
      IsLocalizedModule S (nativeActualGlobalEnd_evalAlg a W T).toLinearMap) :
    let a := nativeActualContractionGammaHom π
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
    Function.Bijective (Zariski.localized (X := End T)
      (Y := Module.End R (NativeActualGlobalSections T)) S (nativeActualGlobalEndPush a T).toLinearMap) := by
  let a := nativeActualContractionGammaHom π
  let A : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra R A := (show R →+* A from nativeActualOpenBaseScalar a W).toAlgebra
  letI : IsLocalization S A := ringLoc
  letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  letI : Module.FinitePresentation R (NativeActualGlobalSections T) := fp
  letI : Module R (chartSections W T) := nativeActualContractionSectionModule π W T
  letI : IsScalarTower R A (chartSections W T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Algebra R (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseAlgebra a W T
  let r : NativeActualGlobalSections T →ₗ[R] chartSections W T :=
    nativeActualContractionTopSectionRestrict π W T
  let u : End T →ₗ[R] Module.End R (NativeActualGlobalSections T) :=
    (nativeActualGlobalEndPush a T).toLinearMap
  let v : End T →ₗ[R] Module.End A (chartSections W T) :=
    (nativeActualGlobalEnd_evalAlg a W T).toLinearMap
  letI : IsLocalizedModule S r := sLoc
  letI : IsLocalizedModule S v := endLoc
  exact actualFinitePresentedEndPush_localized_bijective
    (R := R) (A := A) (M := NativeActualGlobalSections T) (N := chartSections W T) (E := End T)
    S r u v (nativeActualContractionOpenEnd_reads_global_push π W T)

#print axioms nativeActualContractionOpenEnd_reads_global_push
#print axioms nativeActualContractionEndPush_bijective_on_localized_open
end HigherReconstruction.D5ActualAffine
end
