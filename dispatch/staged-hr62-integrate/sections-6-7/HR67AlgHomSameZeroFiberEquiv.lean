import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Two onto algebra maps from the same ring with the same
zero-fibre give the unique comparison reading both original
maps on each representative. The quotients are by literal kernels. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
universe u v w z
variable {k : Type u} {A : Type v} {B : Type w} {C : Type z}
  [Field k] [Ring A] [Ring B] [Ring C] [Algebra k A] [Algebra k B] [Algebra k C]
  (f : A →ₐ[k] B) (g : A →ₐ[k] C)

local notation "I" => (RingHom.ker (AlgHom.toRingHom f))
local notation "j" => (Ideal.Quotient.mkₐ k I)

private def algHom_sameZeroFiber_desc (h : ∀ x : A, f x = 0 ↔ g x = 0) :
    (A ⧸ I) →ₐ[k] C :=
  Ideal.Quotient.liftₐ I g (fun x hx => (h x).mp (RingHom.mem_ker.mp hx))

private theorem algHom_sameZeroFiber_desc_bijective
    (h : ∀ x : A, f x = 0 ↔ g x = 0) (hg : Function.Surjective g) :
    Function.Bijective (algHom_sameZeroFiber_desc f g h) := by
  let p : (A ⧸ I) →ₐ[k] C := algHom_sameZeroFiber_desc f g h
  change Function.Bijective p
  constructor
  · intro u v huv
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I u
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I v
    have he : g x = g y := huv
    have hg0 : g (x - y) = 0 := (map_sub g x y).trans (sub_eq_zero.mpr he)
    have hf0 : f (x - y) = 0 := (h (x-y)).mpr hg0
    have hi : x - y ∈ I := RingHom.mem_ker.mpr hf0
    have hj : j (x - y) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hi
    exact sub_eq_zero.mp ((map_sub j x y).symm.trans hj)
  · intro c
    obtain ⟨x, hx⟩ := hg c
    exact ⟨j x, hx⟩

def algHom_surjectiveSameZeroFiberEquiv
    (h : ∀ x : A, f x = 0 ↔ g x = 0)
    (hf : Function.Surjective f) (hg : Function.Surjective g) : B ≃ₐ[k] C :=
  (Ideal.quotientKerAlgEquivOfSurjective (f:=f) hf).symm.trans
    (AlgEquiv.ofBijective (algHom_sameZeroFiber_desc f g h)
      (algHom_sameZeroFiber_desc_bijective f g h hg))

theorem algHom_surjectiveSameZeroFiberEquiv_apply
    (h : ∀ x : A, f x = 0 ↔ g x = 0)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (x : A) :
    algHom_surjectiveSameZeroFiberEquiv f g h hf hg (f x) = g x := by
  let E : (A ⧸ I) ≃ₐ[k] B := Ideal.quotientKerAlgEquivOfSurjective (f:=f) hf
  let p : (A ⧸ I) →ₐ[k] C := algHom_sameZeroFiber_desc f g h
  have hE : E (j x) = f x := rfl
  have hi : E.symm (f x) = j x :=
    (congrArg E.symm hE.symm).trans (E.symm_apply_apply (j x))
  change p (E.symm (f x)) = g x
  exact (congrArg p hi).trans rfl

#print axioms algHom_surjectiveSameZeroFiberEquiv_apply
end HigherReconstruction.FiniteQuotient.Recognition
