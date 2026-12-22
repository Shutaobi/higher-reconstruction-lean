import HigherReconstruction.IAKernel
import HigherReconstruction.IASplit

/-!
# A noncommutative central dimension step, from surface kernels to arbitrary third syzygies
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Central
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 22000
variable {R A B : Type u} [CommRing R] [Ring A] [Ring B] [Algebra R A]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    {t : R} {ρ : A →+* B}


def TwoKernels (B : Type u) [Ring B] : Prop :=
  ∀ {n m : ℕ} (f : (Fin n → B) →ₗ[B] (Fin m → B)), Module.Projective B (LinearMap.ker f)

variable [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R A]

omit [IsLocalRing R] in
theorem finite_sub {n : ℕ} (L : Submodule A (Fin n → A)) : Module.Finite R L :=
  Module.Finite.of_injective (L.subtype.restrictScalars R) L.subtype_injective

namespace Cut
variable (h : Cut t ρ)
include h

theorem proj_three (ht : t ∈ maximalIdeal R) (bound : TwoKernels B)
    {n m l : ℕ} (f : (Fin n → A) →ₗ[A] (Fin m → A)) (g : (Fin m → A) →ₗ[A] (Fin l → A))
    (e : ∀ y, g y = 0 ↔ ∃ x, f x = y) :
    Module.Projective A (LinearMap.ker f) := by
  obtain ⟨f₀,hf⟩ := descend ((cols ρ m).comp f)
  haveI := bound f₀
  haveI := finite_sub (R:=R) (LinearMap.ker f)
  haveI := Module.Finite.of_restrictScalars_finite R A (LinearMap.ker f)
  obtain ⟨_,p,ep⟩ := Module.Finite.exists_fin' A (LinearMap.ker f)
  exact h.lifts (restrict f hf) (h.restrict_ker f hf) p ep ht
    (fun x hx => Subtype.ext (h.reg_cols x.val (congrArg Subtype.val hx)))
    (h.restrict_surj f g hf e)

theorem finite_bound (ht : t ∈ maximalIdeal R) (bound : TwoKernels B) :
    ThreeBound R A := by
  intro X _ _ _ _ _
  haveI := Module.Finite.of_restrictScalars_finite R A X
  obtain ⟨l,p,ep⟩ := Module.Finite.exists_fin' A X
  let J := LinearMap.ker p
  haveI := finite_sub (R:=R) J
  haveI := Module.Finite.of_restrictScalars_finite R A J
  obtain ⟨m,b,eb⟩ := Module.Finite.exists_fin' A J
  let L := LinearMap.ker b
  haveI := finite_sub (R:=R) L
  haveI := Module.Finite.of_restrictScalars_finite R A L
  obtain ⟨n,a,ea⟩ := Module.Finite.exists_fin' A L
  let f := L.subtype.comp a
  let g := J.subtype.comp b
  have exactness (y : Fin m → A) : g y = 0 ↔ ∃ x, f x = y := by
    constructor
    · intro z
      have hy : y ∈ L := Subtype.ext z
      obtain ⟨x,hx⟩ := ea ⟨y,hy⟩
      exact ⟨x,congrArg Subtype.val hx⟩
    · rintro ⟨x,rfl⟩
      exact congrArg Subtype.val (show b (a x).val = 0 from (a x).property)
  let F := LinearMap.ker f
  haveI := finite_sub (R:=R) F
  haveI : Module.Projective A F := h.proj_three ht bound f g exactness
  refine ⟨3,le_rfl,Resolution.step J.subtype p J.subtype_injective ep
    (fun y => ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨x,hx⟩ => hx ▸ x.property⟩)
    (Resolution.step L.subtype b L.subtype_injective eb
      (fun y => ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨x,hx⟩ => hx ▸ x.property⟩)
      (Resolution.step F.subtype a F.subtype_injective ea ?_ (Resolution.base F)))⟩
  intro y
  exact ⟨fun z => ⟨⟨y,congrArg Subtype.val z⟩,rfl⟩,
    fun ⟨x,hx⟩ => hx ▸ Subtype.ext (show f x.val = 0 from x.property)⟩

theorem unrestricted (k : Type u) [Field k] [Algebra k A]
    (ht : t ∈ maximalIdeal R) (bound : TwoKernels B) : ThirdProjective A :=
  ThreeBound.to_third k R (h.finite_bound ht bound)

#print axioms proj_three
#print axioms finite_bound
#print axioms unrestricted
end Cut

end HigherReconstruction.FiniteQuotient.Central

