import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.Pi

/-! A local-to-global check for the actual central pushforward:
after proving that the actual End map is bijective, the identification
of each original projector is forced by its action on sections. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.CentralPush

universe u
variable {S Δ X : Type u} [CommRing S] [Ring Δ] [Algebra S Δ]
  [AddCommGroup X] [Module S X]
  {I : Type u} [Fintype I]
  {M : I → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module S (M i)]
  (push : Δ →ₐ[S] Module.End S X)
  (j : ∀ k, M k →ₗ[S] X) (p : ∀ k, X →ₗ[S] M k)

/-- Projector equality is tested in the literal original summands. The
split decomposition is supplied by the chosen central bundle (pushing
split maps preserves the splitting). -/
theorem projector (v : I → Δ) (a : I)
    (total : ∀ x : X, ∑ k : I, j k (p k x) = x)
    (diagonal : ∀ y, push (v a) (j a y) = j a y)
    (offDiagonal : ∀ k, k ≠ a → ∀ y, push (v a) (j k y) = 0) :
    push (v a) = (j a).comp (p a) := by
  apply LinearMap.ext
  intro x
  change push (v a) x = j a (p a x)
  conv_lhs => rw [← total x]
  rw [map_sum,Finset.sum_eq_single a]
  · exact diagonal _
  · intro k _ hk
    exact offDiagonal k hk _
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Evaluate the original restriction of the action after an injective
map into the chosen covering sections. Neither standard-projector
compatibility nor a second abstract End-algebra iso is an input. The
two local equations are literal action on the chosen summand of the
bundle; for the free summand they evaluate on the given unit. -/
theorem marked_push
    {Y : Type u} [AddCommGroup Y] [Module S Y] (restrict : X →ₗ[S] Y)
    (resInj : Function.Injective restrict)
    (v : I → Δ) (bij : Function.Bijective push)
    (total : ∀ x : X, ∑ k : I, j k (p k x) = x)
    (atOwn : ∀ a y, restrict (push (v a) (j a y)) = restrict (j a y))
    (atOther : ∀ a k, k ≠ a → ∀ y, restrict (push (v a) (j k y)) = 0) :
    ∃ e : Δ ≃ₐ[S] Module.End S X,
      (∀ z, e z = push z) ∧ (∀ a, e (v a) = (j a).comp (p a)) := by
  refine ⟨AlgEquiv.ofBijective push bij, fun _ => rfl, fun a => ?_⟩
  change push (v a) = _
  apply projector push j p v a total
  · intro y
    exact resInj (atOwn a y)
  · intro k hk y
    exact resInj ((atOther a k hk y).trans (map_zero _).symm)

/-- Scalar normalization is on the actual unit of the marked trivial
summand, not an independently chosen automorphism of the center. -/
theorem free_unit (ι₀ : S →ₗ[S] X) (ρ₀ : X →ₗ[S] S)
    (split : ρ₀.comp ι₀ = LinearMap.id) (a : S) :
    ρ₀ (push (algebraMap S Δ a) (ι₀ 1)) = a := by
  have h : ρ₀ (ι₀ 1) = 1 := LinearMap.congr_fun split 1
  rw [AlgHom.commutes]
  change ρ₀ (a • ι₀ 1) = a
  rw [map_smul,h,smul_eq_mul,mul_one]

#print axioms free_unit
#print axioms projector
#print axioms marked_push
end HigherReconstruction.D5Contact.Formal.Geometry.CentralPush
