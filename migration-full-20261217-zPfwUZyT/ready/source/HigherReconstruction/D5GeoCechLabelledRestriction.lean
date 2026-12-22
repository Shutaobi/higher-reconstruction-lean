import HigherReconstruction.D5GeoCechRingCut
import HigherReconstruction.D5GeoCechOnColumns

/-! Original completed cover to labelled central pushforwards. `Δ` denotes
the global sections of End of the original *restricted* tilting bundle,
not End of a separately chosen direct sum. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
variable {R S Γ P Q L P' Q' Δ : Type u} [CommRing R] [CommRing S]
  [Ring Γ] [Algebra R Γ] [Ring P] [Algebra R P]
  [AddCommGroup Q] [Module R Q] [AddCommGroup L] [Module R L]
  [Ring P'] [Algebra R P'] [AddCommGroup Q'] [Module R Q']
  [Ring Δ] [Algebra S Δ]
  (f : FibreMap R S) (i : Γ →ₐ[R] P) (d : P →ₗ[R] Q) (g : Q →ₗ[R] L)
  (r : P →ₐ[R] P') (e₀ : Mod f.t P ≃ₗ[R] P')
  (e₁ : Mod f.t Q ≃ₗ[R] Q') (d' : P' →ₗ[R] Q')
  (inc : Δ →+* P') (ρ : Γ →+* Δ)

/-- `inc` is the actual global-to-local restriction on the reduced cover,
and `ρ` is restriction of the actual global endomorphisms along t=0.
Their composite is checked against the same original augmentation.
Injectivity and the image of `inc` are the Čech equalizer property,
not a McKay endomorphism-algebra identification. -/
theorem markedSpecialization_of_cover
    (hr : ∀ x, e₀ (reduce f.t P x) = r x)
    (hd : ∀ x, e₁ (cut f.t d x) = d' (e₀ x))
    (hi : Function.Injective i)
    (h₀ : Function.Exact i.toLinearMap d) (h₁ : Function.Exact d g)
    (reg₀ : Regular f.t Q) (reg₁ : Regular f.t L)
    (inj : Function.Injective inc)
    (image : ∀ y, (∃ z, inc z = y) ↔ d' y = 0)
    (comm : ∀ x, inc (ρ x) = r (i x))
    (scalars : ∀ (a : R), ρ (algebraMap R Γ a) = algebraMap S Δ (f.q a)) :
    ∃ p : MarkedSpecialization (Γ:=Γ) (Δ:=Δ) f, p.red = ρ := by
  obtain ⟨A, p, _, on, ker, _⟩ :=
    marked_cut_ring r e₀ e₁ d' hr hd hi h₀ h₁ reg₀ reg₁
  have onto : Function.Surjective ρ := by
    intro y
    -- Use the global cut's constructed image, rather than any
    -- isomorphism of abstract endomorphism rings.
    obtain ⟨w,hw⟩ := Time.onto f.t P (e₀.symm (inc y))
    have hz : reduce f.t Q (d w) = 0 := by
      apply e₁.injective
      rw [← cut_apply (t:=f.t) d w, hd, map_zero, hw, LinearEquiv.apply_symm_apply]
      exact (image _).mp ⟨y,rfl⟩
    obtain ⟨x,hx⟩ := lift_cycle h₀ h₁ reg₁ w hz
    change reduce f.t P (i x) = reduce f.t P w at hx
    refine ⟨x,inj ?_⟩
    rw [comm, ← hr, hx, hw, LinearEquiv.apply_symm_apply]
  refine ⟨⟨ρ,scalars,onto,?_⟩,rfl⟩
  intro x
  constructor
  · intro h
    apply (ker x).mp
    apply Subtype.ext
    change (p x : P') = 0
    rw [on,← comm,h,map_zero]
  · intro h
    apply inj
    calc
      inc (ρ x) = r (i x) := comm x
      _ = (p x : P') := (on x).symm
      _ = inc 0 := (congrArg (fun a : A => (a : P')) ((ker x).mpr h)).trans
        (map_zero inc).symm

#print axioms markedSpecialization_of_cover
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open Edge Disk GenericDoubleRoot Singular Affine Cech BalancedModel
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic
attribute [local instance] Disk.Ordered.scalars local_ring noeth Fibre.MF.scalars
universe u
variable {K : Type u} [Field K] [CharZero K] {c : K}
variable {Γ Δ P Q L : Type u} [Ring Γ] [Algebra (Local.BaseRing c) Γ]
  [Ring Δ] [Algebra (centralRing K) Δ] [Ring P] [Algebra (Local.BaseRing c) P]
  [AddCommGroup Q] [Module (Local.BaseRing c) Q] [AddCommGroup L] [Module (Local.BaseRing c) L]
  (p : Time.MarkedSpecialization (Γ:=Γ) (Δ:=Δ) (timeMap c))
  (i : Γ →ₐ[Local.BaseRing c] P) (d : P →ₗ[Local.BaseRing c] Q)
  (g : Q →ₗ[Local.BaseRing c] L)
  (v : Option V → Γ) (idem : ∀ j, v j * v j = v j)
  (B A : V → Type u)
  [∀ j, AddCommGroup (B j)] [∀ j, Module (centralRing K) (B j)]
  [∀ j, AddCommGroup (A j)] [∀ j, Module (centralRing K) (A j)]

set_option maxRecDepth 8000
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 400000

include idem in
/-- `B` is the family of actual pushforwards of the restricted summands.
`evaluate` evaluates the original eᵢ–e₀ column of global sections at the
unit of the original free summand. Only `mckay` changes from these actual
pushforwards to the fixed labelled central McKay family `A`. -/
theorem onColumns_of_labelled_sections
    (evaluate : ∀ j, Time.fixed (R:=centralRing K) (p.red (v (some j))) (p.red (v none))
      ≃ₗ[centralRing K] B j)
    (mckay : ∀ j, B j ≃ₗ[centralRing K] A j)
    (inj : Function.Injective i) (h : Function.Exact i.toLinearMap d) (e : Function.Exact d g)
    (r₀ : Time.Regular (Local.time c) Q) (r₁ : Time.Regular (Local.time c) L) :
    OnColumns (c:=c) d (fun j => i (v j)) A :=
  onColumns_of_reduction p i d g v idem A inj h e r₀ r₁
    (fun j => ⟨(evaluate j).trans (mckay j)⟩)

#print axioms onColumns_of_labelled_sections
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
