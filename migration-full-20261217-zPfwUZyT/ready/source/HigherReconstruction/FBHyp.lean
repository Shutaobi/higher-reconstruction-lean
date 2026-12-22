import HigherReconstruction.FAResult

/-!
# Reducing finite free modules across a quotient by one nonzerodivisor
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open scoped Classical
universe u

variable {S R M : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
  {m n : ℕ}


structure Hyp (S R : Type u) [CommRing S] [CommRing R] [Algebra S R] where
  w : S
  reg : Function.Injective (fun x : S => w * x)
  onto : Function.Surjective (algebraMap S R)
  zero : ∀ x, algebraMap S R x = 0 ↔ ∃ y, w*y=x

namespace Hyp
variable (h : Hyp S R)

theorem kill : algebraMap S R h.w = 0 := (h.zero _).mpr ⟨1,mul_one _⟩

theorem annihilate (x : M) : h.w • x = 0 := by
  rw [←IsScalarTower.algebraMap_smul R,h.kill,zero_smul]

def scalar : Slice S S S R where
  i := LinearMap.lsmul S S h.w
  p := Algebra.linearMap S R
  inj := h.reg
  onto := h.onto
  exactness := h.zero

def reduced (n : ℕ) : (Fin n → S) →ₗ[S] (Fin n → R) :=
  LinearMap.pi (fun j => h.scalar.p.comp (LinearMap.proj j))

theorem reduced_at (x : Fin n → S) (j : Fin n) :
    h.reduced n x j = algebraMap S R (x j) := rfl

theorem surj (n : ℕ) : Function.Surjective (h.reduced n) := by
  intro y
  choose x hx using fun j => h.onto (y j)
  exact ⟨x,funext hx⟩

theorem kernel (x : Fin n → S) : h.reduced n x = 0 ↔ ∃ y : Fin n → S, h.w • y = x := by
  constructor
  · intro hx
    choose y hy using fun j => (h.zero (x j)).mp (congrFun hx j)
    exact ⟨y,funext hy⟩
  · rintro ⟨y,rfl⟩
    rw [map_smul,h.annihilate]

theorem cancel (n : ℕ) : Function.Injective (fun x : Fin n → S => h.w • x) :=
  fun _ _ e => funext fun j => h.reg (congrFun e j)

def pow (n : ℕ) : Slice S (Fin n → S) (Fin n → S) (Fin n → R) where
  i := LinearMap.lsmul S _ h.w
  p := h.reduced n
  inj := h.cancel n
  onto := h.surj n
  exactness := h.kernel

include h in
theorem change {X Y : Type u} [AddCommGroup X] [Module S X] [Module R X] [IsScalarTower S R X]
    [AddCommGroup Y] [Module S Y] [Module R Y] [IsScalarTower S R Y] (f : X →ₗ[S] Y) :
    ∃ b : X →ₗ[R] Y, ∀ x, b x = f x := by
  let b : X →ₗ[R] Y := {
    toFun := f
    map_add' := map_add f
    map_smul' := by
      intro r x
      obtain ⟨a,rfl⟩ := h.onto r
      exact (congrArg f (IsScalarTower.algebraMap_smul R a x)).trans
        ((map_smul f a x).trans (IsScalarTower.algebraMap_smul R a (f x)).symm) }
  exact ⟨b,fun _ => rfl⟩

theorem down (f : (Fin n → S) →ₗ[S] M) :
    ∃ b : (Fin n → R) →ₗ[R] M, ∀ x, b (h.reduced n x) = f x := by
  obtain ⟨c,hc⟩ := (h.pow n).descend f (fun x => by
    change f (h.w • x) = _
    rw [map_smul,h.annihilate])
  obtain ⟨b,hb⟩ := h.change c
  exact ⟨b,fun x => (hb _).trans (hc x)⟩

#print axioms scalar
#print axioms pow
#print axioms down
end Hyp
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

