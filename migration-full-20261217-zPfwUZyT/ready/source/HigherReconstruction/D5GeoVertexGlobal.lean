import HigherReconstruction.D5GeoStable

/-!
# From Čech cycles to the ordinary stable algebra

We keep track of the free vertex throughout. Here Γ is the literal
subalgebra of degree-zero cochains, Λ the algebra in the augmented
complex, u the pushforward on endomorphisms, and the column map
extends a section along the projection to the structure sheaf.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry


namespace Local
open FiniteQuotient Standard BalancedModel
universe u
variable (K : Type u) [Field K] {R : Type u} [CommRing R] [Algebra K R]
variable {Λ E : Type*} [Ring Λ] [Ring E] [Algebra R Λ] [Algebra R E]
  {M A : Type u} [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
  [Ring A] [Algebra R A] [Algebra K A] [IsScalarTower K R A]
  (ι : Λ →ₐ[R] E) (hi : Function.Injective ι)
  (u : ι.range →ₐ[R] Module.End R (R × M))
  (j : (R × M) →ₗ[R] ι.range)
  (hj : ∀ t : R × M, u (j t) ((1,0) : R × M) = t)

include hj in
theorem column_injective : Function.Injective j := by
  intro x y e
  exact ((hj x).symm.trans (congrArg (fun g => u g (1,0)) e)).trans (hj y)

variable [Module.IsReflexive R ι.range] {a b : R} (hpair : RegularPair a b)
  (ha : Function.Bijective (RegularPair.localized a u.toLinearMap))
  (hb : Function.Bijective (RegularPair.localized b u.toLinearMap))

def toEnd (hi : Function.Injective ι) (hj : ∀ t : R × M, u (j t) ((1,0) : R × M) = t) (hpair : RegularPair a b)
    (ha : Function.Bijective (RegularPair.localized a u.toLinearMap))
    (hb : Function.Bijective (RegularPair.localized b u.toLinearMap)) :
    Λ ≃ₐ[R] Module.End R (R × M) :=
  (AlgEquiv.ofInjective ι hi).trans (AlgEquiv.ofBijective u
    (hpair.push_bijective j (column_injective ι u j hj) u ha hb.2))

theorem toEnd_apply (x : Λ) : toEnd ι u j hi hj hpair ha hb x = u (ι.rangeRestrict x) := rfl

variable {e : Λ} (q : Λ →ₐ[R] A) (h : QuotientBy q e)
  (he : u (ι.rangeRestrict e) = (C R M).e)

def stable (hi : Function.Injective ι) (hj : ∀ t : R × M, u (j t) ((1,0) : R × M) = t) (hpair : RegularPair a b)
    (ha : Function.Bijective (RegularPair.localized a u.toLinearMap))
    (hb : Function.Bijective (RegularPair.localized b u.toLinearMap))
    (h : QuotientBy q e) (he : u (ι.rangeRestrict e) = (C R M).e) :
    Stable R M ≃ₐ[K] A :=
  Delete.comparison K (toEnd ι u j hi hj hpair ha hb) q h he

theorem stable_apply (z : Module.End R M) :
    stable K ι u j q hi hj hpair ha hb h he (Ideal.Quotient.mk (freeIdeal R M) z) =
      q ((toEnd ι u j hi hj hpair ha hb).symm (push z)) := rfl

theorem stable_inv (x : Λ) :
    (stable K ι u j q hi hj hpair ha hb h he).symm (q x) =
      Ideal.Quotient.mk (freeIdeal R M) (clip (u (ι.rangeRestrict x))) :=
  Delete.comparison_inv K (toEnd ι u j hi hj hpair ha hb) q h he x

include K h he in
theorem stable_kernel (z : Module.End R M) :
    q ((toEnd ι u j hi hj hpair ha hb).symm (push z)) = 0 ↔ ViaFree z :=
  Delete.kernel K (toEnd ι u j hi hj hpair ha hb) q h he z

end Local

end HigherReconstruction.D5Contact.Formal.Geometry
