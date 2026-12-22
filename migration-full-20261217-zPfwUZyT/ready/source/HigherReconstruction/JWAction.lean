import HigherReconstruction.JWFractions

/-!
The cochain map on the two-term localization complex is induced from an
arbitrary actual R-linear endomorphism. Explicitly descend to H¹.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Loc
universe u
variable {R : Type u} [CommRing R] (t : R) (D : Type u) [AddCommGroup D] [Module R D]
set_option maxHeartbeats 400000
open LocalizedModule

def onLocalized (g : Module.End R D) : Module.End R (L t D) :=
  IsLocalizedModule.map (S t) (enter t D) (enter t D) g

theorem chain (g : Module.End R D) :
    (onLocalized t D g).comp (enter t D) = (enter t D).comp g :=
  IsLocalizedModule.map_comp (S t) (enter t D) (enter t D) g

def onH (g : Module.End R D) : Module.End R (H t D) :=
  (LinearMap.range (enter t D)).mapQ (LinearMap.range (enter t D)) (onLocalized t D g) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨g x,(LinearMap.congr_fun (chain t D g) x).symm⟩)

theorem onH_layer (g : Module.End R D) (n : ℕ) (x : D) :
    onH t D g (layer t D n x) = layer t D n (g x) := by
  change project t D (onLocalized t D g (LocalizedModule.mk x (den t n))) = _
  exact congrArg (project t D) (IsLocalizedModule.map_LocalizedModules (S t) g x (den t n))

theorem layer_zero (n : ℕ) (x : D) (cancel : ∀ i : ℕ, Function.Injective (fun d : D => t^i • d)) :
    layer t D n x = 0 ↔ ∃ y, x = t^n • y := by
  change Submodule.Quotient.mk (LocalizedModule.mk x (den t n)) =
    (0 : H t D) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y,hy⟩
    change LocalizedModule.mk y (1 : S t) = LocalizedModule.mk x (den t n) at hy
    obtain ⟨s,hs⟩ := LocalizedModule.mk_eq.mp hy
    obtain ⟨i,hi⟩ := s.property
    rw [one_smul] at hs
    refine ⟨y,cancel i ?_⟩
    change t^i • x = t^i • t^n • y
    change t^i = (s : R) at hi
    rw [hi]
    exact hs.symm
  · rintro ⟨y,rfl⟩
    exact ⟨y,LocalizedModule.mk_eq.mpr ⟨1,by rw [one_smul,one_smul,one_smul];rfl⟩⟩

#print axioms onLocalized
#print axioms chain
#print axioms onH
#print axioms onH_layer
#print axioms layer_zero
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Loc
