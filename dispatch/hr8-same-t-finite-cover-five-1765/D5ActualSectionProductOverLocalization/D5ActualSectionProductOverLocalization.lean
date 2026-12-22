import D5ActualSectionsRestrictionOverLocalized
import D5ActualFiniteProductLocalization

/-! A finite product of actual restrictions over the source O-ring
localizes when each coordinate localizes at the literal image of
the same original denominator submonoid. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}}

def NativeActualSectionFaceLocalizesAtOriginal
    (U V W : X.Opens) (hV : V ≤ U) (hW : W ≤ V) (T : X.Modules) (S : Submonoid (X.presheaf.obj (op U))) : Prop :=
  letI : Algebra (X.presheaf.obj (op U)) (X.presheaf.obj (op V)) := (nativeActualOpenRingRestriction U V hV).toAlgebra
  letI : Module (X.presheaf.obj (op V)) (chartSections W T) := nativeActualSectionModule V W hW T
  IsLocalizedModule (Algebra.algebraMapSubmonoid (X.presheaf.obj (op V)) S)
    (show chartSections V T →ₗ[X.presheaf.obj (op V)] chartSections W T from nativeActualSectionsRestriction V W hW T)

theorem nativeActualSectionProductOver_localized
    {I : Type v} [Fintype I] [DecidableEq I]
    (U : X.Opens) (V W : I → X.Opens) (hV : ∀ i, V i ≤ U) (hW : ∀ i, W i ≤ V i)
    (T : X.Modules) (S : Submonoid (X.presheaf.obj (op U)))
    (loc : ∀ i, NativeActualSectionFaceLocalizesAtOriginal U (V i) (W i) (hV i) (hW i) T S) :
    letI (i : I) : Module (X.presheaf.obj (op U)) (chartSections (V i) T) := nativeActualSectionModule U (V i) (hV i) T
    letI (i : I) : Module (X.presheaf.obj (op U)) (chartSections (W i) T) := nativeActualSectionModule U (W i) ((hW i).trans (hV i)) T
    IsLocalizedModule S (LinearMap.pi fun i =>
      (nativeActualSectionsRestrictionOver U (V i) (W i) (hV i) (hW i) T).comp (LinearMap.proj i)) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  letI (i : I) : Module R (chartSections (V i) T) := nativeActualSectionModule U (V i) (hV i) T
  letI (i : I) : Module R (chartSections (W i) T) := nativeActualSectionModule U (W i) ((hW i).trans (hV i)) T
  let r (i : I) : chartSections (V i) T →ₗ[R] chartSections (W i) T :=
    nativeActualSectionsRestrictionOver U (V i) (W i) (hV i) (hW i) T
  have coordinate (i : I) : IsLocalizedModule S (r i) :=
    nativeActualSectionsRestrictionOver_localized U (V i) (W i) (hV i) (hW i) T S (loc i)
  exact actualFiniteRestrictions_isLocalizedModule S r coordinate

#print axioms nativeActualSectionProductOver_localized
end HigherReconstruction.D5ActualAffine
end
