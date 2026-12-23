import HigherReconstruction.KDCorner

/-! Native categorical consumer of the four-variable PV kernel resolution.
The returned forward arrow is definitionally constrained to be `image.map u`.
Neither an isomorphism Γ(N) ≅ Γ(k) nor its objectwise equality is assumed. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace HigherReconstruction.FiniteQuotient.ExactImage
open Periodic
universe u v
variable {R : Type u} [CommRing R] {O : Type v} {D : Cat.{u} O}
  {Γ : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], O}
  (image : ExactImage R D Γ)

include image in
private theorem pvFreePowerZero22 (free : D.IsZero (Γ R)) (n : ℕ) :
    D.IsZero (Γ (Fin n → R)) := by
  classical
  let pr (j : Fin n) : (Fin n → R) →ₗ[R] R := LinearMap.proj j
  let inc (j : Fin n) : R →ₗ[R] (Fin n → R) := LinearMap.single R (fun _ : Fin n => R) j
  have decomp : (∑ j, (inc j).comp (pr j)) = LinearMap.id := by
    apply LinearMap.ext
    intro y
    rw [LinearMap.sum_apply]
    change (∑ j : Fin n, Pi.single j (y j)) = y
    exact LinearMap.sum_single_apply (φ := fun _ : Fin n => R) y
  change D.one (Γ (Fin n → R)) = 0
  rw [← image.identity, ← decomp, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [← image.comp, D.to_zero free (image.map (pr j)), D.zero_mul]

private theorem pvImageZeroAcross22 {A B : O} (e : D.Iso A B 0) (z : D.IsZero A) :
    D.IsZero B := by
  change D.one B = 0
  rw [← e.right, D.from_zero z e.hom, D.mul_zero]

variable [IsNoetherianRing R]
private theorem pvKernelDrop22 {A B : Type u}
    [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B]
    (p : A →ₗ[R] B) (onto : Function.Surjective p) (z : D.IsZero (Γ ↥(LinearMap.ker p))) :
    ∃ e : D.Iso (Γ A) (Γ B) 0, e.hom = image.map p := by
  obtain ⟨_,tr⟩ := image.seq (LinearMap.ker p).subtype p Subtype.val_injective onto (by
    intro y
    constructor
    · intro hy
      exact ⟨⟨y,hy⟩,rfl⟩
    · rintro ⟨w,rfl⟩
      exact w.property)
  exact tr.drop_first z

/-- Use with u = the vacuum projection and f,g,h respectively the actual
d₄, (d₃,s₃), and (q,r) ↦ [(0,q,r)] in the native exterior bases. -/
theorem originalPVMarkedVacuumFrom14722 [IsLocalRing R]
    {N : Type u} [AddCommGroup N] [Module R N] [Module.Finite R N]
    (free : D.IsZero (Γ R)) (u : N →ₗ[R] (R ⧸ IsLocalRing.maximalIdeal R))
    (onto : Function.Surjective u)
    (f : (Fin 1 → R) →ₗ[R] (Fin 4 → R))
    (g : (Fin 4 → R) →ₗ[R] (Fin 7 → R))
    (h : (Fin 7 → R) →ₗ[R] ↥(LinearMap.ker u))
    (inj : Function.Injective f) (fg : Function.Exact f g)
    (gh : Function.Exact g h) (endOnto : Function.Surjective h) :
    ∃ e : D.Iso (Γ N) (Γ (R ⧸ IsLocalRing.maximalIdeal R)) 0, e.hom = image.map u := by
  let lift : (Fin 4 → R) →ₗ[R] ↥(LinearMap.ker h) :=
    g.codRestrict (LinearMap.ker h) (fun w => gh.apply_apply_eq_zero w)
  have surj : Function.Surjective lift := by
    intro x
    obtain ⟨w,hw⟩ := (gh x.val).mp x.property
    exact ⟨w,Subtype.ext hw⟩
  have row : ∀ y, lift y = 0 ↔ ∃ x, f x = y := by
    intro y
    have z : lift y = 0 ↔ g y = 0 :=
      ⟨fun he => congrArg Subtype.val he, fun he => Subtype.ext he⟩
    exact z.trans (fg y)
  obtain ⟨_,tr⟩ := image.seq f lift inj surj row
  obtain ⟨e₁,_⟩ := tr.drop_first (pvFreePowerZero22 image free 1)
  have z₁ := pvImageZeroAcross22 e₁ (pvFreePowerZero22 image free 4)
  obtain ⟨e₂,_⟩ := pvKernelDrop22 image h endOnto z₁
  exact pvKernelDrop22 image u onto (pvImageZeroAcross22 e₂ (pvFreePowerZero22 image free 7))

end HigherReconstruction.FiniteQuotient.ExactImage
#print axioms HigherReconstruction.FiniteQuotient.ExactImage.originalPVMarkedVacuumFrom14722
