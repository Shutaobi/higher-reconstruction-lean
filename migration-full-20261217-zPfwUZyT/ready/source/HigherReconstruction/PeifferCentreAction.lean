import HigherReconstruction.PeifferCentrePrincipal

/-! # The change of Čech denominator is natural for the actual centre action

This includes both left and right multiplication by A, since each is
linear over Z(A), without requiring any linearity over the geometric base
of a future isomorphism between two different coefficient algebras. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
open PowerSeries
variable {k Z A D : Type*} [Field k] [CommRing Z] [Algebra (O k) Z]
  [AddCommGroup A] [Module (O k) A] [Module Z A] [IsScalarTower (O k) Z A]
  [AddCommGroup D] [Module (O k) D] [Module Z D] [IsScalarTower (O k) Z D]

variable (g : Z)
  (h : (Ideal.span {algebraMap (O k) Z X}).radical = (Ideal.span {g}).radical)
  (f : A →ₗ[Z] D) [IsLocalizedModule (Submonoid.powers g) f]
set_option maxHeartbeats 900000

def actCentral (u : A →ₗ[Z] A) :
    Module.End (O k) (D ⧸ LinearMap.range (f.restrictScalars (O k))) :=
  (LinearMap.range (f.restrictScalars (O k))).mapQ _
    ((IsLocalizedModule.map (Submonoid.powers g) f f u).restrictScalars (O k)) (by
      rintro _ ⟨x,rfl⟩
      exact ⟨u x,(IsLocalizedModule.map_apply (Submonoid.powers g) f f u x).symm⟩)

theorem localizationComparison_natural (u : A →ₗ[Z] A) (z : D) :
    localizationComparison g h f (IsLocalizedModule.map (Submonoid.powers g) f f u z) =
    onLocalized (u.restrictScalars (O k)) (localizationComparison g h f z) := by
  letI := cofinal_localization X g h f
  let e := (localizationComparison g h f).toLinearMap
  let v := (IsLocalizedModule.map (Submonoid.powers g) f f u).restrictScalars (O k)
  have w : e.comp v = (onLocalized (u.restrictScalars (O k))).comp e := by
    apply IsLocalizedModule.linearMap_ext (Submonoid.powers (X : O k))
      (f.restrictScalars (O k)) (lattice (k:=k) (B:=A))
    apply LinearMap.ext
    intro x
    change localizationComparison g h f
      (IsLocalizedModule.map (Submonoid.powers g) f f u (f x)) =
      onLocalized (u.restrictScalars (O k)) (localizationComparison g h f (f x))
    rw [IsLocalizedModule.map_apply, localizationComparison_apply,
      localizationComparison_apply, onLocalized_lattice]
    rfl
  exact DFunLike.congr_fun w z

theorem principalComparison_natural (u : A →ₗ[Z] A)
    (z : D ⧸ LinearMap.range (f.restrictScalars (O k))) :
    principalComparison g h f (actCentral (k:=k) g f u z) =
    onPrincipal (u.restrictScalars (O k)) (principalComparison g h f z) := by
  obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective _ z
  exact congrArg (principal (k:=k)) (localizationComparison_natural g h f u y)

#print axioms principalComparison_natural
end HigherReconstruction.ResidueDual.Series

