import D5ActualAtlasSectionsRestriction
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-! A genuine nested-open transition for one original affine endomorphism.
The source scalar on the smallest open is the composite of the actual
two restrictions. A denominator already inverted on the middle open
remains a unit on the smaller one, without assuming a new End square. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualSectionEnd_nestedLocalization_natural
    (U V W : X.Opens) (hV : V ≤ U) (hW : W ≤ V) (T : X.Modules)
    (S : Submonoid (X.presheaf.obj (op U)))
    (ringLoc :
      letI : Algebra (X.presheaf.obj (op U)) (X.presheaf.obj (op V)) :=
        (X.presheaf.map (homOfLE hV).op).hom.toAlgebra
      IsLocalization S (X.presheaf.obj (op V)))
    (moduleLoc : letI : Module (X.presheaf.obj (op U)) (chartSections V T) := nativeActualSectionModule U V hV T
      IsLocalizedModule S
        (show chartSections U T →ₗ[X.presheaf.obj (op U)] chartSections V T from
          nativeActualSectionsRestriction U V hV T))
    (f : Module.End (chartRing U) (chartSections U T))
    (g : Module.End (chartRing V) (chartSections V T))
    (k : Module.End (chartRing W) (chartSections W T))
    (onV : ∀ x, g (nativeActualSectionsRestriction U V hV T x) =
      nativeActualSectionsRestriction U V hV T (f x))
    (onW : ∀ x, k (nativeActualSectionsRestriction U W (hW.trans hV) T x) =
      nativeActualSectionsRestriction U W (hW.trans hV) T (f x))
    (y : chartSections V T) :
    nativeActualSectionsRestriction V W hW T (g y) =
      k (nativeActualSectionsRestriction V W hW T y) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let B : CommRingCat.{u} := X.presheaf.obj (op V)
  let C : CommRingCat.{u} := X.presheaf.obj (op W)
  let uv : R →+* B := (X.presheaf.map (homOfLE hV).op).hom
  let vw : B →+* C := (X.presheaf.map (homOfLE hW).op).hom
  letI : Algebra R B := uv.toAlgebra
  letI : Algebra R C := (vw.comp uv).toAlgebra
  letI : IsLocalization S B := ringLoc
  letI : Module R (chartSections V T) := nativeActualSectionModule U V hV T
  letI : Module B (chartSections W T) := nativeActualSectionModule V W hW T
  letI : Module R (chartSections W T) := Module.compHom (chartSections W T) (vw.comp uv)
  letI : IsScalarTower R B (chartSections V T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower R B (chartSections W T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower R C (chartSections W T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let s : chartSections U T →ₗ[R] chartSections V T := nativeActualSectionsRestriction U V hV T
  let tB : chartSections V T →ₗ[B] chartSections W T := nativeActualSectionsRestriction V W hW T
  let t : chartSections V T →ₗ[R] chartSections W T := tB.restrictScalars R
  let gB : Module.End B (chartSections V T) := g
  let kC : Module.End C (chartSections W T) := k
  let gR : Module.End R (chartSections V T) := gB.restrictScalars R
  let kR : Module.End R (chartSections W T) := kC.restrictScalars R
  letI : IsLocalizedModule S s := moduleLoc
  have units (a : S) : IsUnit (algebraMap R (Module.End R (chartSections W T)) (a : R)) := by
    have hu : IsUnit (algebraMap R C (a : R)) := (IsLocalization.map_units B a).map vw
    apply (Module.End.isUnit_iff _).mpr
    change Function.Bijective (fun z : chartSections W T => algebraMap R C (a : R) • z)
    exact hu.smul_bijective
  have eq : t.comp gR = kR.comp t := by
    apply IsLocalizedModule.ext S s units
    apply LinearMap.ext
    intro x
    change t (g (s x)) = k (t (s x))
    calc
      _ = t (s (f x)) := congrArg t (onV x)
      _ = nativeActualSectionsRestriction U W (hW.trans hV) T (f x) :=
        (nativeActualSectionsRestriction_comp_apply U V W hV hW T (f x)).symm
      _ = k (nativeActualSectionsRestriction U W (hW.trans hV) T x) := (onW x).symm
      _ = _ := congrArg k (nativeActualSectionsRestriction_comp_apply U V W hV hW T x)
  exact LinearMap.congr_fun eq y

#print axioms nativeActualSectionEnd_nestedLocalization_natural

end HigherReconstruction.D5ActualAffine
end
