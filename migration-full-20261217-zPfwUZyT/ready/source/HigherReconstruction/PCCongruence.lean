import HigherReconstruction.PCPairing

/-!
# Descent of a linear expression on a tensor through two quotients

It is enough to check simultaneous congruence on pairs of pure factors.
Splittings are used only as vector-space test maps in the proof.
No splitting enters the descended value.
-/
noncomputable section
namespace HigherReconstruction.PCTensor
open HigherReconstruction.CompletedBarAdicTower
open scoped TensorProduct
universe u

section Tensor
variable {k : Type u} [Field k] {A B C D Z : Type u}
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
  [AddCommGroup Z] [Module k Z]

theorem tensor_congr {p : A →ₗ[k] C} {q : B →ₗ[k] D}
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (f g : A ⊗[k] B →ₗ[k] Z)
    (h : ∀ a a' b b', p a = p a' → q b = q b' → f (a ⊗ₜ[k] b) = g (a' ⊗ₜ[k] b'))
    {x y : A ⊗[k] B} (he : TensorProduct.map p q x = TensorProduct.map p q y) :
    f x = g y := by
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  obtain ⟨t,ht⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  have es : Function.RightInverse s p := LinearMap.ext_iff.mp hs
  have et : Function.RightInverse t q := LinearMap.ext_iff.mp ht
  have ee : f = g := by
    apply TensorProduct.ext'
    exact fun a b => h a a b b rfl rfl
  subst g
  have aux (v : A ⊗[k] B) :
      f v = f (TensorProduct.map s t (TensorProduct.map p q v)) := by
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add _ _ ha hb =>
      simp only [map_add]
      exact congrArg₂ (· + ·) ha hb
    | tmul a b =>
      exact h a (s (p a)) b (t (q b)) (es _).symm (et _).symm
  exact (aux x).trans ((congrArg (fun z => f (TensorProduct.map s t z)) he).trans (aux y).symm)
end Tensor

section Modules
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
  {V W : Type u} [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
  [AddCommGroup W] [Module k W] [Module R W] [IsScalarTower k R W]
  (I : Ideal R) (j : ℕ)

theorem quotient_congr (f : V →ₗ[R] W) {x y : V}
    (h : moduleMk k R V I j x = moduleMk k R V I j y) :
    moduleMk k R W I j (f x) = moduleMk k R W I j (f y) :=
  congrArg ((ModulePower R V I j).mapQ (ModulePower R W I j) f
    (Pairing.preserves_power I f j)) h

theorem ring_congr {a b : R} (h : moduleMk k R R I j a = moduleMk k R R I j b) :
    ringMk k R I j a = ringMk k R I j b := by
  have hz : moduleMk k R R I j (a-b) = 0 := by rw [map_sub,h,sub_self]
  change (Submodule.Quotient.mk (a-b) : ModuleQuot R R I j) = 0 at hz
  rw [← sub_eq_zero,← map_sub]
  apply (Ideal.Quotient.eq_zero_iff_mem).mpr
  have he : ModulePower R R I j ≤ I^j := Submodule.smul_le.mpr (by
    intro r hr s _
    exact Ideal.mul_mem_right s _ hr)
  rw [Submodule.Quotient.mk_eq_zero] at hz
  exact he hz

end Modules
#print axioms tensor_congr
#print axioms quotient_congr
#print axioms ring_congr
end HigherReconstruction.PCTensor
