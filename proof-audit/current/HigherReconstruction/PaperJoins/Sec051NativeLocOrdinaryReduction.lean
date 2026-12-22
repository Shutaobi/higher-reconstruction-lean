import HigherReconstruction.JWAction

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Loc.OriginalReductionPC
open HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Loc
universe u
variable {R X Y : Type u} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (t : R) (p : X →ₗ[R] Y)

def localMap : L t X →ₗ[R] L t Y :=
  IsLocalizedModule.map (S t) (enter t X) (enter t Y) p

theorem localMap_enter (x : X) : localMap t p (enter t X x) = enter t Y (p x) :=
  IsLocalizedModule.map_apply (S t) (enter t X) (enter t Y) p x

/-- Map on the native cokernel of entering the actual module localization.
An arbitrary source is allowed to have t-torsion; neither entering map is assumed injective. -/
def mapH : H t X →ₗ[R] H t Y :=
  (LinearMap.range (enter t X)).mapQ (LinearMap.range (enter t Y)) (localMap t p) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨p x,(localMap_enter t p x).symm⟩)

theorem mapH_layer (n : ℕ) (x : X) : mapH t p (layer t X n x) = layer t Y n (p x) := by
  change project t Y (localMap t p (LocalizedModule.mk x (den t n))) = _
  exact congrArg (project t Y) (IsLocalizedModule.map_LocalizedModules (S t) p x (den t n))

theorem mapH_square (a : Module.End R X) (b : Module.End R Y)
    (h : p.comp a = b.comp p) (z : H t X) :
    mapH t p (onH t X a z) = onH t Y b (mapH t p z) := by
  obtain ⟨n,x,rfl⟩ := rep t X z
  rw [onH_layer, mapH_layer, mapH_layer, onH_layer]
  exact congrArg (layer t Y n) (LinearMap.congr_fun h x)

theorem localMap_injective (kill : ∀ x, p x = 0 → ∃ n : ℕ, t^n • x = 0) :
    Function.Injective (localMap t p) := by
  apply IsLocalizedModule.injective_of_map_zero (S t) (enter t X)
  intro x hx
  rw [localMap_enter] at hx
  obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_zero_iff (S t) (enter t Y)).mp hx
  have hpx : p ((s : R) • x) = 0 := (map_smul p (s : R) x).trans hs
  obtain ⟨n,hn⟩ := kill _ hpx
  apply (IsLocalizedModule.eq_zero_iff (S t) (enter t X)).mpr
  refine ⟨den t n * s,?_⟩
  change (t^n * (s : R)) • x = 0
  exact (mul_smul (t^n) (s : R) x).trans hn

theorem mapH_injective (onto : Function.Surjective p)
    (kill : ∀ x, p x = 0 → ∃ n : ℕ, t^n • x = 0) :
    Function.Injective (mapH t p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨v,rfl⟩ := (LinearMap.range (enter t X)).mkQ_surjective z
  have hq : project t Y (localMap t p v) = 0 := hz
  obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
  obtain ⟨x,rfl⟩ := onto y
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨x,localMap_injective t p kill ((localMap_enter t p x).trans hy)⟩

theorem mapH_surjective (onto : Function.Surjective p) : Function.Surjective (mapH t p) := by
  intro z
  obtain ⟨n,y,rfl⟩ := rep t Y z
  obtain ⟨x,rfl⟩ := onto y
  exact ⟨layer t X n x,mapH_layer t p n x⟩

def equivH (onto : Function.Surjective p) (kill : ∀ x, p x = 0 → ∃ n : ℕ, t^n • x = 0) :
    H t X ≃ₗ[R] H t Y :=
  LinearEquiv.ofBijective (mapH t p) ⟨mapH_injective t p onto kill,mapH_surjective t p onto⟩

theorem equivH_layer (onto : Function.Surjective p) (kill : ∀ x, p x = 0 → ∃ n : ℕ, t^n • x = 0)
    (n : ℕ) (x : X) :
    equivH t p onto kill (layer t X n x) = layer t Y n (p x) := mapH_layer t p n x

#print axioms mapH_square
#print axioms localMap_injective
#print axioms equivH_layer
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Loc.OriginalReductionPC
end
