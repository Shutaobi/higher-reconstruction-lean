import HigherReconstruction.PaperJoins.Sec051OriginalTorsionComplexH1ToCechAndSandwich
import Mathlib.RingTheory.Finiteness.Ideal

/- Uncompiled. Actual Jacobson-power support on every module, actual lifts
constructed using injectivity, and the literal quotient homology map.
No additional geometric witness is assumed. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
open HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport
universe u
variable {Z : Type u} [CommRing Z]

section Support
variable {M : Type u} [AddCommGroup M] [Module Z M]
theorem originalJacPowerTorsionIff51 [IsNoetherianRing Z] (τ : Z) (J : Ideal Z)
    (hs : (Ideal.span ({τ} : Set Z)).radical = J) (x : M) :
    x ∈ gam τ M ↔ ∃ n : ℕ, ∀ a ∈ J^n, a • x = 0 := by
  have hfg : J.FG := (isNoetherian_def.mp (inferInstance : IsNoetherian Z Z)) J
  have hJ : J ≤ (Ideal.span ({τ} : Set Z)).radical := le_of_eq hs.symm
  obtain ⟨r,hr⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ hfg
  constructor
  · intro hx
    obtain ⟨q,hq⟩ := hx
    obtain ⟨n,hn⟩ := q.property
    change τ^n = (q : Z) at hn
    change (q : Z) • x = 0 at hq
    rw [←hn] at hq
    have hin : J^(r*n) ≤ Ideal.span ({τ^n} : Set Z) := by
      rw [pow_mul,←Ideal.span_singleton_pow]
      exact Ideal.pow_right_mono hr n
    refine ⟨r*n,fun a ha => ?_⟩
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton'.mp (hin ha)
    rw [←hb,mul_smul,hq,smul_zero]
  · rintro ⟨n,h⟩
    have ht : τ ∈ J := hs ▸ (Ideal.le_radical (Ideal.mem_span_singleton_self τ))
    have hx : τ^n • x=0 := h _ (Ideal.pow_mem_pow ht n)
    exact ⟨⟨τ^n,n,rfl⟩,hx⟩
end Support

section Resolution
variable {B E F G : Type u}
    [AddCommGroup B] [Module Z B] [AddCommGroup E] [Module Z E]
    [AddCommGroup F] [Module Z F] [AddCommGroup G] [Module Z G]
    (t : Z) (j : B →ₗ[Z] E) (f : E →ₗ[Z] F) (g : F →ₗ[Z] G)
    (hj : Function.Injective j)
    (h0 : LinearMap.ker f = LinearMap.range j)
    (h1 : LinearMap.ker g = LinearMap.range f)

include h0 hj in
/-- Produce a genuine lift through the two given injectives. -/
theorem actualFirstTwoInjectiveLifts51 [iE : Module.Injective Z E] [iF : Module.Injective Z F]
    (v : B →ₗ[Z] B) :
    ∃ (u0 : E →ₗ[Z] E) (u1 : F →ₗ[Z] F),
      (∀ b, u0 (j b) = j (v b)) ∧ (∀ e, u1 (f e) = f (u0 e)) := by
  obtain ⟨u0,hu0⟩ := iE.out j hj (j.comp v)
  have huj (b : B) : u0 (j b) = j (v b) := hu0 b
  have kills : LinearMap.ker f ≤ LinearMap.ker (f.comp u0) := by
    intro e he
    have h : e ∈ LinearMap.range j := by rw [←h0]; exact he
    obtain ⟨b,rfl⟩ := h
    change f (u0 (j b)) = 0
    rw [huj]
    have h : j (v b) ∈ LinearMap.ker f := by rw [h0]; exact ⟨v b,rfl⟩
    exact h
  let q : LinearMap.range f →ₗ[Z] F :=
    ((LinearMap.ker f).liftQ (f.comp u0) kills).comp
      (LinearMap.quotKerEquivRange f).symm.toLinearMap
  have hq (e : E) : q (LinearMap.rangeRestrict f e) = f (u0 e) := by
    change (LinearMap.ker f).liftQ (f.comp u0) kills
      ((LinearMap.quotKerEquivRange f).symm ⟨f e,⟨e,rfl⟩⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  obtain ⟨u1,hu1⟩ := iF.out (LinearMap.range f).subtype Subtype.val_injective q
  refine ⟨u0,u1,huj,fun e => ?_⟩
  exact (hu1 (LinearMap.rangeRestrict f e)).trans (hq e)

/-- The actual map on cycles induced by u1, not transport across the Čech
comparison. Preservation of cycles follows from the original ker g=image f. -/
def actualGammaCycleMap51 (u0 : E →ₗ[Z] E) (u1 : F →ₗ[Z] F)
    (huf : ∀ e, u1 (f e) = f (u0 e)) : Z1 t g →ₗ[Z] Z1 t g :=
  ((onGam t u1).comp (Z1 t g).subtype).codRestrict (Z1 t g) (by
    intro d
    have hg : onGam t g d.val=0 := d.property
    have h : g d.val.val=0 := congrArg (fun x : gam t G => x.val) hg
    have hr : d.val.val ∈ LinearMap.range f := by rw [←h1]; exact h
    obtain ⟨e,he⟩ := hr
    have hfe : f (u0 e) ∈ LinearMap.ker g := by rw [h1]; exact ⟨u0 e,rfl⟩
    apply Subtype.ext
    change g (u1 d.val.val)=0
    rw [←he,huf]
    exact hfe)

/-- Actual map on the quotient by the actual image of Γf. -/
def actualGammaH1Map51 (u0 : E →ₗ[Z] E) (u1 : F →ₗ[Z] F)
    (huf : ∀ e, u1 (f e) = f (u0 e)) : H1 t f g h1 →ₗ[Z] H1 t f g h1 :=
  (LinearMap.range (d0cycle t f g h1)).mapQ (LinearMap.range (d0cycle t f g h1))
    (actualGammaCycleMap51 t f g h1 u0 u1 huf) (by
    rintro d ⟨w,rfl⟩
    exact ⟨onGam t u0 w,Subtype.ext (Subtype.ext (huf w.val).symm)⟩)

theorem actualGammaEquivOnClass51 [IsNoetherianRing Z] [Module.Injective Z E]
    (d : Z1 t g) :
    injectiveTorsionCohomologyEquiv51 t j f g hj h0 h1 (Submodule.Quotient.mk d) =
      boundary51 t j f g hj h0 h1 d := by
  simp only [injectiveTorsionCohomologyEquiv51,LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- Naturality on ALL classes for the actual quotient homology map. In
particular different choices of genuine lifts give the same H¹ map. -/
theorem actualGammaH1Naturality51 [IsNoetherianRing Z] [Module.Injective Z E]
    (v : B →ₗ[Z] B) (u0 : E →ₗ[Z] E) (u1 : F →ₗ[Z] F)
    (huj : ∀ b, u0 (j b)=j (v b)) (huf : ∀ e, u1 (f e)=f (u0 e))
    (z : H1 t f g h1) :
    injectiveTorsionCohomologyEquiv51 t j f g hj h0 h1
      (actualGammaH1Map51 t f g h1 u0 u1 huf z) =
      Loc.onH t B v (injectiveTorsionCohomologyEquiv51 t j f g hj h0 h1 z) := by
  obtain ⟨d,rfl⟩ := (LinearMap.range (d0cycle t f g h1)).mkQ_surjective z
  change injectiveTorsionCohomologyEquiv51 t j f g hj h0 h1
      (Submodule.Quotient.mk (actualGammaCycleMap51 t f g h1 u0 u1 huf d)) =
    Loc.onH t B v
      (injectiveTorsionCohomologyEquiv51 t j f g hj h0 h1 (Submodule.Quotient.mk d))
  rw [actualGammaEquivOnClass51,actualGammaEquivOnClass51]
  exact boundaryNaturalEnd51 t j f g hj h0 h1 v u0 u1 huj huf d
    (actualGammaCycleMap51 t f g h1 u0 u1 huf d) rfl

#print axioms originalJacPowerTorsionIff51
#print axioms actualFirstTwoInjectiveLifts51
#print axioms actualGammaH1Naturality51
end Resolution
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
end
