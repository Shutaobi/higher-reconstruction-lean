import HigherReconstruction.IBSurface
import HigherReconstruction.ICLift
import HigherReconstruction.ICAdjoin

/-!
# From the two annihilator powers and the named summands to all right third syzygies
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Central
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 26000
variable {R S U V : Type u} [CommRing R] [CommRing S]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module S V]
    {t : R} {σ : R →+* S} {q : U →ₛₗ[σ] V}
open HigherReconstruction.D5Contact.Formal.Geometry
open Fibre.FibreLift Recognition.Periodic.Depth


open Fibre.McKay
variable [IsLocalRing R] [IsNoetherianRing R]
    [IsLocalRing S] [IsNoetherianRing S]
    [Module.Finite R U] {x y : R}
    {I : Type} [Fintype I] {W : I → Type u}
    [∀ i, AddCommGroup (W i)] [∀ i, Module S (W i)]

omit [IsLocalRing R] [IsNoetherianRing R] [IsNoetherianRing S] in
theorem surface_finite (c : Classification S W) (e : V ≃ₗ[S] (∀ i, W i)) :
    Module.Finite S V := by
  haveI := c.finite
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem surface (c : Classification S W) (e : V ≃ₗ[S] (∀ i, W i)) {r s : S}
    (h : Pair r s (S × V)) (hr : r ∈ maximalIdeal S) (hs : s ∈ maximalIdeal S) :
    TwoKernels (Module.End S (S × V))ᵐᵒᵖ := by
  haveI := surface_finite c e
  haveI : Module.Finite S (S × V) := finite_pair
  let j (i : I) := (LinearMap.inr S S V).comp
    (e.symm.toLinearMap.comp (LinearMap.single S W i))
  let p (i : I) := (LinearMap.proj i).comp
    (e.toLinearMap.comp (LinearMap.snd S S V))
  intro n m f
  refine surface_bound c (LinearMap.inl S S V) (LinearMap.fst S S V)
    (fun _ => rfl) j p ?_ h hr hs f
  intro i a
  change e (e.symm (Pi.single i a)) i = a
  rw [e.apply_symm_apply,Pi.single_eq_same]

theorem QuotMap.third (k : Type u) [Field k] [Algebra k R] [Module k U] [IsScalarTower k R U]
    (p : QuotMap t q) (ring_ker : ∀ a, σ a = 0 ↔ ∃ b, t*b=a)
    (hx : x ∈ maximalIdeal R) (hy : y ∈ maximalIdeal R) (ht : t ∈ maximalIdeal R)
    (sx : σ x ∈ maximalIdeal S) (sy : σ y ∈ maximalIdeal S)
    (hU : Weak (R × U) [t,y,x]) (hE : Weak (Module.End R (R × U)) [t,y,x])
    (nx : NullPower U t x) (ny : NullPower U t y)
    (c : Classification S W) (e : V ≃ₗ[S] (∀ i, W i)) :
    ThirdProjective (Module.End R (R × U))ᵐᵒᵖ := by
  haveI : Module.Finite R (R × U) := finite_pair
  have d := p.augment ring_ker
  obtain ⟨_,cut,_⟩ := d.regular_cut hx hy hU hE (add_free nx) (add_free ny)
  exact cut.unrestricted k ht
    (surface c e (d.pair (time_first hx hy hU)) sx sy)

#print axioms surface_finite
#print axioms surface
#print axioms QuotMap.third

end HigherReconstruction.FiniteQuotient.Central

