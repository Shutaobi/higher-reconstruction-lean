import HigherReconstruction.D5GeoCech

/-! Exactness can be transported over the principal quotient of
the completed surface without giving the old and new complexes
a common coefficient ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open Cech
universe u
section
variable {A B C A' B' C' : Type u}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    (a : A ≃+ A') (b : B ≃+ B') (c : C ≃+ C')
    {i : A → B} {j : A' → B'} {d : B → C} {e : B' → C'}
    (ci : ∀ x, b (i x) = j (a x)) (cd : ∀ x, c (d x) = e (b x))

include ci in
theorem across_injective (hi : Function.Injective i) : Function.Injective j := by
  intro x y h
  obtain ⟨v,rfl⟩ := a.surjective x
  obtain ⟨w,rfl⟩ := a.surjective y
  rw [←ci,←ci] at h
  exact congrArg a (hi (b.injective h))

include ci cd in
theorem across_exact (hex : Function.Exact i d) : Function.Exact j e := by
  intro x
  obtain ⟨v,rfl⟩ := b.surjective x
  rw [←cd,map_eq_zero_iff _ c.injective,hex v]
  constructor
  · rintro ⟨w,rfl⟩; exact ⟨a w,(ci w).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨w,rfl⟩ := a.surjective y
    exact ⟨w,b.injective ((ci w).trans hy)⟩
end
section
variable {B S A E A' E' : Type u} [CommRing B] [CommRing S]
    [AddCommGroup A] [Module B A] [AddCommGroup E] [Module B E]
    [AddCommGroup A'] [Module S A'] [AddCommGroup E'] [Module S E']
    {M N : ℕ → Type u}
    [∀ n, AddCommGroup (M n)] [∀ n, Module B (M n)]
    [∀ n, AddCommGroup (N n)] [∀ n, Module S (N n)]
    {i : A →ₗ[B] E} {d₀ : E →ₗ[B] M 0} {d : ∀ n, M n →ₗ[B] M (n+1)}
    {j : A' →ₗ[S] E'} {g₀ : E' →ₗ[S] N 0} {g : ∀ n, N n →ₗ[S] N (n+1)}

theorem across_augmented (a : A ≃+ A') (b : E ≃+ E') (m : ∀ n, M n ≃+ N n)
    (source : Augmented i d₀ d)
    (ci : ∀ x, b (i x) = j (a x)) (cd : ∀ x, m 0 (d₀ x) = g₀ (b x))
    (cm : ∀ n x, m (n+1) (d n x) = g n (m n x)) : Augmented j g₀ g :=
  ⟨across_injective a b ci source.inject,
    across_exact a b (m 0) ci cd source.zero,
    across_exact b (m 0) (m 1) cd (cm 0) source.one,
    fun n => across_exact (m n) (m (n+1)) (m (n+2)) (cm n) (cm (n+1)) (source.higher n)⟩
end
#print axioms across_augmented
#print axioms across_exact
#print axioms across_injective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
