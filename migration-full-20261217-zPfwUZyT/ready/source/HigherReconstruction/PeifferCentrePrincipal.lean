import HigherReconstruction.PeifferCentreLocalized
import HigherReconstruction.PeifferCechBuilt

/-! # The concrete localization comparison on principal parts

Identify (A localized at g) / image(A) with our coordinate principal parts
over k[[X]]. No injectivity of A → A[g⁻¹] is assumed. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
open PowerSeries
variable {k Z A D : Type*} [Field k] [CommRing Z] [Algebra (O k) Z]
  [AddCommGroup A] [Module (O k) A] [Module Z A] [IsScalarTower (O k) Z A]
  [AddCommGroup D] [Module (O k) D] [Module Z D] [IsScalarTower (O k) Z D]

instance tensorLattice : IsLocalizedModule (Submonoid.powers (X : O k))
    (lattice (k:=k) (B:=A)) := by
  unfold lattice
  infer_instance

variable (g : Z)
  (h : (Ideal.span {algebraMap (O k) Z X}).radical = (Ideal.span {g}).radical)
  (f : A →ₗ[Z] D) [IsLocalizedModule (Submonoid.powers g) f]

include h in
def localizationComparison : D ≃ₗ[O k] Localized k A := by
  letI := cofinal_localization X g h f
  exact IsLocalizedModule.linearEquiv (Submonoid.powers X)
    (f.restrictScalars (O k)) lattice

set_option maxHeartbeats 800000 in
theorem localizationComparison_apply (x : A) :
    localizationComparison g h f (f x) = lattice (k:=k) x := by
  letI := cofinal_localization X g h f
  unfold localizationComparison
  exact IsLocalizedModule.linearEquiv_apply (Submonoid.powers (X : O k))
    (f.restrictScalars (O k)) (lattice (k:=k) (B:=A)) x

include h in
def principalComparison :
    (D ⧸ LinearMap.range (f.restrictScalars (O k))) ≃ₗ[O k] Principal k A := by
  refine Submodule.Quotient.equiv _ _ (localizationComparison g h f) ?_
  ext z
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,(localizationComparison_apply g h f x).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨f x,⟨x,rfl⟩,localizationComparison_apply g h f x⟩

variable (k A) in
abbrev AtCentral :=
  letI := Module.compHom (LocalizedModule (Submonoid.powers g) A) (algebraMap (O k) Z)
  letI : IsScalarTower (O k) Z (LocalizedModule (Submonoid.powers g) A) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  (LocalizedModule (Submonoid.powers g) A) ⧸
    LinearMap.range ((LocalizedModule.mkLinearMap (Submonoid.powers g) A).restrictScalars (O k))

include h in
def atCentral :
    letI := Module.compHom (LocalizedModule (Submonoid.powers g) A) (algebraMap (O k) Z)
    letI : IsScalarTower (O k) Z (LocalizedModule (Submonoid.powers g) A) :=
      IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    AtCentral k A g ≃ₗ[O k] Principal k A := by
  letI := Module.compHom (LocalizedModule (Submonoid.powers g) A) (algebraMap (O k) Z)
  letI : IsScalarTower (O k) Z (LocalizedModule (Submonoid.powers g) A) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact principalComparison g h (LocalizedModule.mkLinearMap (Submonoid.powers g) A)

#print axioms principalComparison
#print axioms atCentral
end HigherReconstruction.ResidueDual.Series

