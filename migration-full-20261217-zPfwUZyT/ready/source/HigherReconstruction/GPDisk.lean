import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Algebra.Hom
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Matrix factorizations and the ambient time disk
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
    {m n p : ℕ} {f : S}
set_option maxHeartbeats 1000000



/-- Free terms F₀=Sⁿ and F₁=Sᵐ, so coker d₁ is the represented module. -/
structure MF (S : Type u) [CommRing S] (f : S) (m n : ℕ) where
  d₀ : (Fin n → S) →ₗ[S] (Fin m → S)
  d₁ : (Fin m → S) →ₗ[S] (Fin n → S)
  d₀₁ : ∀ x, d₀ (d₁ x) = f • x
  d₁₀ : ∀ y, d₁ (d₀ y) = f • y

/-- A K-rational one-parameter cut in a commutative ambient algebra. -/
structure Disk (K S T : Type u) [Field K] [CommRing S] [CommRing T]
    [Algebra K S] [Algebra K T] where
  φ : S →ₐ[K] T
  t : S
  inj : Function.Injective (t * ·)
  onto : Function.Surjective φ
  ker : ∀ x, φ x = 0 ↔ ∃ y, t*y=x

namespace Disk
variable (D : Disk K S T)

def onFree (n : ℕ) : (Fin n → S) →ₗ[K] (Fin n → T) :=
  LinearMap.pi fun i => D.φ.toLinearMap.comp (LinearMap.proj i)

theorem onFree_apply (n : ℕ) (x : Fin n → S) (i : Fin n) : D.onFree n x i = D.φ (x i) := rfl

theorem onFree_onto (n : ℕ) : Function.Surjective (D.onFree n) := by
  intro x
  choose y hy using fun i => D.onto (x i)
  exact ⟨y,funext hy⟩

theorem kill : D.φ D.t = 0 := (D.ker _).mpr ⟨1,mul_one _⟩

theorem onFree_smul (n : ℕ) (s : S) (x : Fin n → S) :
    D.onFree n (s • x) = D.φ s • D.onFree n x :=
  funext fun i => map_mul D.φ s (x i)

theorem onFree_ker (n : ℕ) (x : Fin n → S) : D.onFree n x = 0 ↔ ∃ y, D.t • y = x := by
  constructor
  · intro h
    choose y hy using fun i => (D.ker (x i)).mp (congrFun h i)
    exact ⟨y,funext hy⟩
  · rintro ⟨y,rfl⟩
    rw [onFree_smul,D.kill,zero_smul]

theorem onFree_inj (n : ℕ) : Function.Injective (fun x : Fin n → S => D.t • x) :=
  fun _ _ h => funext fun i => D.inj (congrFun h i)

#print axioms onFree_ker
#print axioms onFree_inj
end Disk

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

