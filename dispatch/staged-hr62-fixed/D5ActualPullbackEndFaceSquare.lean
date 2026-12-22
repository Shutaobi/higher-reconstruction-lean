import D5ActualPullbackEndFaceExt
import D5ActualChartModulePullbackEndRead
import D5ActualSectionsEndQCLocalization

/-! Comparison of actual End restrictions with a genuine affine
pullback of the same T, on a true localized face. The only
compatibility supplied as input is the underlying actual section
square and the two pure-section readbacks, not the End square. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

theorem nativeActualPullbackEndFace_commutes
    (g : Y ⟶ X) (T : X.Modules) (T' : Y.Modules) (U V : X.Opens) (h : V ≤ U)
    (h' : g ⁻¹ᵁ V ≤ g ⁻¹ᵁ U)
    (S : Submonoid (X.presheaf.obj (op U)))
    (S' : Submonoid (Y.presheaf.obj (op (g ⁻¹ᵁ U))))
    (ringLoc : NativeActualRingLocalizes U V h S)
    (modLoc : NativeActualModuleLocalizes U V h T S)
    (orig : NativeActualEndLocalization U V h T S)
    (new : NativeActualEndLocalization (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) h' T' S')
    (PU : NativeActualChartModulePullback g U T T')
    (PV : NativeActualChartModulePullback g V T T')
    (onU : NativeActualEndOnOpen T U → NativeActualEndOnOpen T' (g ⁻¹ᵁ U))
    (onV : NativeActualEndOnOpen T V → NativeActualEndOnOpen T' (g ⁻¹ᵁ V))
    (readU : ∀ f x, onU f (PU.sections x) = PU.sections (f x))
    (readV : ∀ f x, onV f (PV.sections x) = PV.sections (f x))
    (square : ∀ x : chartSections U T,
      PV.sections (nativeActualSectionsRestriction U V h T x) =
        nativeActualSectionsRestriction (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) h' T' (PU.sections x))
    (f : NativeActualEndOnOpen T U) :
    new.map (onU f) = onV (orig.map f) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let A : CommRingCat.{u} := X.presheaf.obj (op V)
  let D : CommRingCat.{u} := Y.presheaf.obj (op (g ⁻¹ᵁ V))
  letI : Algebra R A := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : Algebra A D := (g.app V).hom.toAlgebra
  letI : Module R (chartSections V T) := nativeActualSectionModule U V h T
  letI : IsScalarTower R A (chartSections V T) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : Module A (chartSections (g ⁻¹ᵁ V) T') :=
    Module.compHom (chartSections (g ⁻¹ᵁ V) T') (g.app V).hom
  letI : IsScalarTower A D (chartSections (g ⁻¹ᵁ V) T') := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsLocalization S A := ringLoc
  let r : chartSections U T →ₗ[R] chartSections V T := nativeActualSectionsRestriction U V h T
  letI : IsLocalizedModule S r := modLoc
  let r' := nativeActualSectionsRestriction (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) h' T'
  let η : chartSections V T →ₗ[A] chartSections (g ⁻¹ᵁ V) T' := PV.sections
  have H : IsBaseChange D η := IsBaseChange.of_equiv PV.comparison PV.reads
  apply actualPullbackEnd_ext_from_original_localized_face (D := D) S r η H
  intro x
  calc
    _ = new.map (onU f) (r' (PU.sections x)) :=
      congrArg (new.map (onU f)) (square x)
    _ = r' (onU f (PU.sections x)) := new.reads (onU f) (PU.sections x)
    _ = r' (PU.sections (f x)) := congrArg r' (readU f x)
    _ = PV.sections (r (f x)) := (square (f x)).symm
    _ = PV.sections (orig.map f (r x)) := congrArg PV.sections (orig.reads f x).symm
    _ = _ := (readV (orig.map f) (r x)).symm

#print axioms nativeActualPullbackEndFace_commutes
end HigherReconstruction.D5ActualAffine
end
