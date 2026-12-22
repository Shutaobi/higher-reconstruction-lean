import HigherReconstruction.DiagonalBRTVFiniteMF

/-! Construct the literal two-periodic factorization from an *actual*
length-one finite projective presentation over the ambient ring. The
only extra input is central scalar F killing the actual cokernel; no
existence of such a presentation for arbitrary R-modules is asserted. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u w

structure AmbientProjectivePresentation31 (A : Type u) [CommRing A] (F : A)
    (M : Type w) [AddCommGroup M] [Module A M] where
  E : Type u
  O : Type u
  [addE : AddCommGroup E]
  [addO : AddCommGroup O]
  [modE : Module A E]
  [modO : Module A O]
  [finE : Module.Finite A E]
  [finO : Module.Finite A O]
  [projE : Module.Projective A E]
  [projO : Module.Projective A O]
  d₁ : O →ₗ[A] E
  augment : E →ₗ[A] M
  injective : Function.Injective d₁
  surjective : Function.Surjective augment
  exactAtE : LinearMap.ker augment = LinearMap.range d₁
  killed : ∀ m : M, F • m = 0

attribute [instance] AmbientProjectivePresentation31.addE AmbientProjectivePresentation31.addO
  AmbientProjectivePresentation31.modE AmbientProjectivePresentation31.modO
  AmbientProjectivePresentation31.finE AmbientProjectivePresentation31.finO
  AmbientProjectivePresentation31.projE AmbientProjectivePresentation31.projO

namespace AmbientProjectivePresentation31
variable {A : Type u} [CommRing A] {F : A}
variable {M : Type w} [AddCommGroup M] [Module A M]
variable (s : AmbientProjectivePresentation31 A F M)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300

def timesFToRange31 : s.E →ₗ[A] LinearMap.range s.d₁ :=
  ((F • LinearMap.id) : s.E →ₗ[A] s.E).codRestrict (LinearMap.range s.d₁) (by
    intro x
    change F • x ∈ LinearMap.range s.d₁
    rw [← s.exactAtE]
    change s.augment (F • x) = 0
    rw [map_smul, s.killed])

def backF31 : s.E →ₗ[A] s.O :=
  (LinearEquiv.ofInjective s.d₁ s.injective).symm.toLinearMap.comp s.timesFToRange31

theorem d₁_backF31_apply (x : s.E) : s.d₁ (s.backF31 x) = F • x := by
  let e := LinearEquiv.ofInjective s.d₁ s.injective
  exact congrArg Subtype.val (e.apply_symm_apply (s.timesFToRange31 x))

theorem backF31_d₁_apply (x : s.O) : s.backF31 (s.d₁ x) = F • x := by
  apply s.injective
  exact (s.d₁_backF31_apply (s.d₁ x)).trans (map_smul s.d₁ F x).symm

def finiteMF31 : FiniteMF A F where
  E := s.E
  O := s.O
  d₀ := s.backF31
  d₁ := s.d₁
  even := LinearMap.ext s.d₁_backF31_apply
  odd := LinearMap.ext s.backF31_d₁_apply

#print axioms timesFToRange31
#print axioms d₁_backF31_apply
#print axioms backF31_d₁_apply
#print axioms finiteMF31
end AmbientProjectivePresentation31
end HigherReconstruction.PointRecovery.Morita.Z2
end
