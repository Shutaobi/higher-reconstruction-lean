import D5ActualAtlasSectionsRestriction
import D5ActualRestrictionSplitLocalization
import D5ActualCoordinatesLocalization

/-! The original T, on the original chart U, is equipped with the
literal natural inclusion and projection of a finite free sheaf
presentation. No global free ambient sheaf or choice of a different T
is required. The fixture may be given locally on U. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v

structure NativeActualChartFreeRetract {X : Scheme.{u}} (T : X.Modules)
    (U : X.Opens) (I : Type v) where
  inclusion (V : X.Opens) (_ : V ≤ U) : chartSections V T →ₗ[chartRing V] (I → chartRing V)
  projection (V : X.Opens) (_ : V ≤ U) : (I → chartRing V) →ₗ[chartRing V] chartSections V T
  split (V : X.Opens) (hV : V ≤ U) (x : chartSections V T) :
    projection V hV (inclusion V hV x) = x
  readInclusion {V W : X.Opens} (hVU : V ≤ U) (hWV : W ≤ V)
      (x : chartSections V T) (k : I) :
    inclusion W (hWV.trans hVU) (nativeActualSectionsRestriction V W hWV T x) k =
      (X.presheaf.map (homOfLE hWV).op).hom (inclusion V hVU x k)
  readProjection {V W : X.Opens} (hVU : V ≤ U) (hWV : W ≤ V) (x : I → chartRing V) :
    nativeActualSectionsRestriction V W hWV T (projection V hVU x) =
      projection W (hWV.trans hVU) (fun k => (X.presheaf.map (homOfLE hWV).op).hom (x k))

theorem nativeActualChartFreeRetract_localized
    {X : Scheme.{u}} {T : X.Modules} {U : X.Opens} {I : Type v} [Fintype I] [DecidableEq I]
    (P : NativeActualChartFreeRetract T U I) (W : X.Opens) (h : W ≤ U)
    (S : Submonoid (X.presheaf.obj (op U)))
    (ringLoc :
      letI : Algebra (X.presheaf.obj (op U)) (X.presheaf.obj (op W)) :=
        (X.presheaf.map (homOfLE h).op).hom.toAlgebra
      IsLocalization S (X.presheaf.obj (op W))) :
    letI : Module (X.presheaf.obj (op U)) (chartSections W T) := nativeActualSectionModule U W h T
    IsLocalizedModule S
      (show chartSections U T →ₗ[X.presheaf.obj (op U)] chartSections W T from
        nativeActualSectionsRestriction U W h T) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra R D := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : IsLocalization S D := ringLoc
  letI : Module R (chartSections W T) := nativeActualSectionModule U W h T
  letI : IsScalarTower R D (chartSections W T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let adj : (I → R) →ₗ[R] (I → D) := LinearMap.compLeft (Algebra.linearMap R D) I
  let r : chartSections U T →ₗ[R] chartSections W T := nativeActualSectionsRestriction U W h T
  let i₀ : chartSections U T →ₗ[R] (I → R) := P.inclusion U le_rfl
  let p₀ : (I → R) →ₗ[R] chartSections U T := P.projection U le_rfl
  let iW : chartSections W T →ₗ[D] (I → D) := P.inclusion W h
  let pW : (I → D) →ₗ[D] chartSections W T := P.projection W h
  letI : IsScalarTower R D (I → D) := by
    apply IsScalarTower.of_algebraMap_smul
    intro a x
    funext k
    exact (Algebra.smul_def a (x k)).symm
  let i₁ : chartSections W T →ₗ[R] (I → D) := iW.restrictScalars R
  let p₁ : (I → D) →ₗ[R] chartSections W T := pW.restrictScalars R
  change IsLocalizedModule S r
  have localizedCoordinates : IsLocalizedModule S adj := actualCoordinates_isLocalizedModule S
  refine actualRestriction_isLocalizedModule_of_split S adj r i₀ p₀ i₁ p₁ localizedCoordinates
    (P.split U le_rfl) (P.split W h) ?_ ?_
  · intro x
    funext k
    change (X.presheaf.map (homOfLE h).op).hom (P.inclusion U le_rfl x k) =
      P.inclusion W h (nativeActualSectionsRestriction U W h T x) k
    exact (P.readInclusion le_rfl h x k).symm
  · intro x
    change P.projection W h (fun k => (X.presheaf.map (homOfLE h).op).hom (x k)) =
      nativeActualSectionsRestriction U W h T (P.projection U le_rfl x)
    exact (P.readProjection le_rfl h x).symm

#print axioms nativeActualChartFreeRetract_localized
end HigherReconstruction.D5ActualAffine
end
