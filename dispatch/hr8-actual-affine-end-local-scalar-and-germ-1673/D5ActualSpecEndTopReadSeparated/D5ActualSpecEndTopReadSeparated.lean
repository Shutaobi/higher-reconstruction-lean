import D5ActualSpecEndBasicReadsSeparated
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-! The one remaining affine hypothesis is the genuine module restriction
being a localization at the specified principal denominator. When it
holds, the actual End map is determined by actual top sections, via the
actual smaller opens; no matrix frame is put in by hand. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualEnd_localizedRestriction_of_eq
    (U W : X.Opens) (h : W ≤ U) (T : X.Modules) (f g : T ⟶ T)
    (S : Submonoid (X.presheaf.obj (op U)))
    (isLoc : letI : Module (X.presheaf.obj (op U)) (chartSections W T) := nativeActualSectionModule U W h T
      IsLocalizedModule S
        (show chartSections U T →ₗ[X.presheaf.obj (op U)] chartSections W T from
          nativeActualSectionsRestriction U W h T))
    (same : evalLinear U T f = evalLinear U T g) :
    evalLinear W T f = evalLinear W T g := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let B : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra R B := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : Module R (chartSections W T) := nativeActualSectionModule U W h T
  letI : IsScalarTower R B (chartSections W T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let r : chartSections U T →ₗ[R] chartSections W T := nativeActualSectionsRestriction U W h T
  letI : IsLocalizedModule S r := isLoc
  let fB : Module.End B (chartSections W T) := evalLinear W T f
  let gB : Module.End B (chartSections W T) := evalLinear W T g
  let fR : Module.End R (chartSections W T) := fB.restrictScalars R
  let gR : Module.End R (chartSections W T) := gB.restrictScalars R
  have eq : fR = gR := by
    apply IsLocalizedModule.linearMap_ext (S:=S) (f:=r) r
    apply LinearMap.ext
    intro x
    change evalLinear W T f (r x) = evalLinear W T g (r x)
    calc
      _ = r (evalLinear U T f x) := evalLinear_restrict U W h T f x
      _ = r (evalLinear U T g x) := congrArg r (LinearMap.congr_fun same x)
      _ = _ := (evalLinear_restrict U W h T g x).symm
  apply LinearMap.ext
  intro x
  exact LinearMap.congr_fun eq x

theorem nativeSpec_actualEnd_eq_of_topRead
    (A : CommRingCat.{u}) (T : (Spec A).Modules) (f g : T ⟶ T)
    (localizes : ∀ a : A,
      let W : (Spec A).Opens := PrimeSpectrum.basicOpen a
      letI : Module ((Spec A).presheaf.obj (op ⊤)) (chartSections W T) :=
        nativeActualSectionModule (⊤ : (Spec A).Opens) W le_top T
      IsLocalizedModule (Submonoid.powers ((Scheme.ΓSpecIso A).inv a))
        (show chartSections (⊤ : (Spec A).Opens) T →ₗ[(Spec A).presheaf.obj (op ⊤)]
            chartSections W T from
          nativeActualSectionsRestriction (⊤ : (Spec A).Opens) W le_top T))
    (same : evalLinear (⊤ : (Spec A).Opens) T f = evalLinear (⊤ : (Spec A).Opens) T g) :
    f = g := by
  apply nativeSpec_actualEnd_eq_of_basicReads A f g
  intro a x
  exact LinearMap.congr_fun
    (nativeActualEnd_localizedRestriction_of_eq (⊤ : (Spec A).Opens) (PrimeSpectrum.basicOpen a)
      le_top T f g (Submonoid.powers ((Scheme.ΓSpecIso A).inv a)) (localizes a) same) x

#print axioms nativeActualEnd_localizedRestriction_of_eq
#print axioms nativeSpec_actualEnd_eq_of_topRead

end HigherReconstruction.D5ActualAffine
end
