import HigherReconstruction.D5GeoCechAlg

/-!
# Changing scalar structures between the two pullbacks

After tensoring over the Cartan coordinate ring with the formal disk
one uses the additional central action of the affine surface algebra.
No flatness over that latter ring is required of the cochains.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Cech
open scoped TensorProduct
open CompletedBarFlatComplex
variable {B : Type*} [CommRing B]


universe u
section
variable {Λ E : Type*} [Ring Λ] [Ring E] [Algebra B Λ] [Algebra B E]
  {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module B (M n)]
  (R : Type*) [CommRing R] [Algebra B R]

def Completed (i : Λ →ₐ[B] E) (d₀ : E →ₗ[B] M 0)
    (d : ∀ n, M n →ₗ[B] M (n+1)) : Prop :=
  Augmented (M:=fun n => R ⊗[B] M n) (i.toLinearMap.lTensor R) (d₀.lTensor R)
    (fun n => (d n).lTensor R) ∧
    (∀ z, z ∈ (base R i).range ↔ d₀.lTensor R z = 0) ∧
    ∃ e : (R ⊗[B] Λ) ≃ₐ[R] (base R i).range, ∀ x, (e x : R ⊗[B] E) = base R i x

theorem finish [Module.Flat B R] {i : Λ →ₐ[B] E} {d₀ : E →ₗ[B] M 0}
    {d : ∀ n, M n →ₗ[B] M (n+1)} (h : Augmented i.toLinearMap d₀ d) :
    Completed R i d₀ d :=
  ⟨complete R h,completed_algebra R h⟩
end

variable {D : Type*} [CommRing D]

theorem recast_pair {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module B X] [Module B Y] [Module B Z] [Module D X] [Module D Y] [Module D Z]
    {f : X →ₗ[B] Y} {g : Y →ₗ[B] Z} {u : X →ₗ[D] Y} {v : Y →ₗ[D] Z}
    (h : Function.Exact f g) (hu : ∀ x, u x = f x) (hv : ∀ y, v y = g y) :
    Function.Exact u v := by
  have H : ⇑u = ⇑f := funext hu
  have G : ⇑v = ⇑g := funext hv
  rw [H,G]
  exact h

variable {Λ E : Type*} [Ring Λ] [Ring E] [Algebra B Λ] [Algebra B E]
  {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module B (M n)]
  {i : Λ →ₐ[B] E} {d₀ : E →ₗ[B] M 0} {d : ∀ n, M n →ₗ[B] M (n+1)}

variable (A : Type*) [CommRing A] [Algebra B A]
  [Algebra D (A ⊗[B] Λ)] [Algebra D (A ⊗[B] E)] [∀ n, Module D (A ⊗[B] M n)]
  {j : (A ⊗[B] Λ) →ₐ[D] (A ⊗[B] E)}
  {g₀ : (A ⊗[B] E) →ₗ[D] (A ⊗[B] M 0)}
  {g : ∀ n, (A ⊗[B] M n) →ₗ[D] (A ⊗[B] M (n+1))}

/-- The maps over D on the pulled back cochains, with their actual values. -/
structure Compatible (i : Λ →ₐ[B] E)
    (d₀ : E →ₗ[B] M 0) (d : ∀ n, M n →ₗ[B] M (n+1))
    (j : (A ⊗[B] Λ) →ₐ[D] (A ⊗[B] E))
    (g₀ : (A ⊗[B] E) →ₗ[D] (A ⊗[B] M 0))
    (g : ∀ n, (A ⊗[B] M n) →ₗ[D] (A ⊗[B] M (n+1))) : Prop where
  unit : ∀ x, j x = base A i x
  first : ∀ x, g₀ x = d₀.lTensor A x
  more : ∀ n x, g n x = (d n).lTensor A x

variable (h : Augmented i.toLinearMap d₀ d) (bound : Bounded M)
  (terms : ∀ n, Module.Flat B (M n)) (c : Compatible A i d₀ d j g₀ g)

include h bound terms c

theorem recast : Augmented (M:=fun n => A ⊗[B] M n) j.toLinearMap g₀ g := by
  have e := pull A h bound terms
  have ej : ∀ x, j.toLinearMap x = i.toLinearMap.lTensor A x := c.unit
  have hj : ⇑j.toLinearMap = ⇑(i.toLinearMap.lTensor A) := funext ej
  exact ⟨hj.symm ▸ e.inject,recast_pair e.zero ej c.first,
    recast_pair e.one c.first (c.more 0),
    fun n => recast_pair (e.higher n) (c.more n) (c.more (n+1))⟩

variable (R : Type*) [CommRing R] [Algebra D R] [Module.Flat D R]

theorem twice : Completed (M:=fun n => A ⊗[B] M n) R j g₀ g :=
  finish (B:=D) (M:=fun n => A ⊗[B] M n) (i:=j) (d₀:=g₀) (d:=g) R
    (recast (B:=B) (D:=D) (M:=M) (i:=i) (d₀:=d₀) (d:=d) (j:=j) (g₀:=g₀) (g:=g)
      A h bound terms c)

end Cech

end HigherReconstruction.D5Contact.Formal.Geometry
