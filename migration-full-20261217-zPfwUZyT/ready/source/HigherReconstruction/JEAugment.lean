import HigherReconstruction.JEBirational
import HigherReconstruction.JEPositive

/-!
# §7.4 acyclicity with the actual unit section as augmentation
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime
open D5Contact.Formal.Geometry.Height IsLocalRing
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 460000
set_option maxRecDepth 3800

namespace Sections
open D5Contact.Formal.Geometry.Cech
variable {A E W : Type u} [CommRing A] [Algebra R A]
  [AddCommGroup E] [Module R E] [AddCommGroup W] [Module R W]
  {F G : ℕ → Type u} [∀ n, AddCommGroup (F n)] [∀ n, Module R (F n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Module R (G n)]

/-- Linear part of a chosen finite affine Čech model. A comparison of
canonical and structure cochains includes the maps on every intersection,
not just an isomorphism of cohomology. The affine Čech computation,
finiteness of sections, crepant trivialization, and vanishing are geometric
inputs. This definition by itself does not assert any vanishing. -/
structure Cover (R A E W : Type u) (F G : ℕ → Type u) [CommRing R]
    [CommRing A] [Algebra R A] [AddCommGroup E] [Module R E]
    [AddCommGroup W] [Module R W]
    [∀ n, AddCommGroup (F n)] [∀ n, Module R (F n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module R (G n)] where
  j : A →ₗ[R] E
  d₀ : E →ₗ[R] F 0
  d : ∀ n, F n →ₗ[R] F (n+1)
  w₀ : W →ₗ[R] G 0
  w : ∀ n, G n →ₗ[R] G (n+1)
  restrict : Function.Injective j
  glue : Function.Exact j d₀
  square₀ : ∀ a, w 0 (w₀ a) = 0
  square : ∀ n a, w (n+1) (w n a) = 0
  frame₀ : W ≃ₗ[R] E
  frame : ∀ n, G n ≃ₗ[R] F n
  comm₀ : ∀ a, frame 0 (w₀ a) = d₀ (frame₀ a)
  comm : ∀ n a, frame (n+1) (w n a) = d n (frame n a)

namespace Cover
variable (X : Cover R A E W F G)

/-- Čech form of the external Murayama A(i)(a) vanishing with zero
boundary and zero divisor. Positive degree n+1 is indexed by n. -/
def vanishing : Prop := ∀ n, Subsingleton (positive (M:=G) X.w₀ X.w n)

abbrev unitSection : R →ₗ[R] E := X.j.comp (Algebra.linearMap R A)

def resolves : Prop := Augmented X.unitSection X.d₀ X.d

theorem unit_augmentation [IsDomain R] [IsNoetherianRing R] [Module.Finite R A]
    (H : Normal R) (e : A →ₐ[R] FractionRing R)
    (generic : Function.Injective e) (v : X.vanishing) : X.resolves := by
  have s := global H e generic
  refine ⟨X.restrict.comp s.1,?_,?_,?_⟩
  · intro x
    rw [X.glue]
    constructor
    · rintro ⟨a,rfl⟩
      obtain ⟨r,rfl⟩ := s.2 a
      exact ⟨r,rfl⟩
    · rintro ⟨r,rfl⟩
      exact ⟨algebraMap R A r,rfl⟩
  · exact trivialize X.frame₀ (X.frame 0) (X.frame 1) X.comm₀ (X.comm 0) X.square₀ (v 0)
  · intro n
    exact trivialize (X.frame n) (X.frame (n+1)) (X.frame (n+2))
      (X.comm n) (X.comm (n+1)) (X.square n) (v (n+1))

#print axioms vanishing
#print axioms unitSection
#print axioms resolves
#print axioms unit_augmentation
end Cover
end Sections
end HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime

