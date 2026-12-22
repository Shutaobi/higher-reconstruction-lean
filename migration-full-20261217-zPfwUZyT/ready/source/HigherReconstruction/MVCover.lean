import HigherReconstruction.HHPeriodStable
import HigherReconstruction.PeifferThrough

/-! Compare the actual endomorphisms modulo arbitrary finite free modules with
the quotient by factorization through *one* specified finite free cover. -/
noncomputable section
namespace HigherReconstruction.Periodic.Support.Cover
open FiniteQuotient
universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  (c : Cover R M)
set_option maxHeartbeats 1450000
set_option maxRecDepth 6500

theorem precisely (z : Module.End R M) :
    Ideal.Quotient.mk (freeIdeal R M) z = 0 ↔ z ∈ c.freePart := by
  rw [stable_zero]
  constructor
  · rintro ⟨F,_,_,_,_,i,p,e⟩
    obtain ⟨l,hl⟩ := Module.projective_lifting_property c.π p c.onto
    refine ⟨l.comp i,?_⟩
    change c.π.comp (l.comp i) = z
    rw [← LinearMap.comp_assoc,hl]
    exact LinearMap.ext e
  · rintro ⟨i,rfl⟩
    exact ⟨Fin c.n → R,inferInstance,inferInstance,inferInstance,inferInstance,
      i,c.π,fun _ => rfl⟩

section Kernels
variable {F U V W : Type u} [Field F] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module F U] [Module F V] [Module F W] (q : U →ₗ[F] V) (p : U →ₗ[F] W)

def commonQuot (a : Function.Surjective q) (b : Function.Surjective p)
    (h : ∀ x, q x = 0 ↔ p x = 0) : V ≃ₗ[F] W :=
  (q.quotKerEquivOfSurjective a).symm.trans
    ((Submodule.quotEquivOfEq (LinearMap.ker q) (LinearMap.ker p)
      (Submodule.ext h)).trans (p.quotKerEquivOfSurjective b))

theorem commonQuot_mk (a : Function.Surjective q) (b : Function.Surjective p)
    (h : ∀ x, q x = 0 ↔ p x = 0) (x : U) : commonQuot q p a b h (q x) = p x := by
  let c := q.quotKerEquivOfSurjective a
  let d := p.quotKerEquivOfSurjective b
  let e := Submodule.quotEquivOfEq (LinearMap.ker q) (LinearMap.ker p) (Submodule.ext h)
  change d (e (c.symm (c ((LinearMap.ker q).mkQ x)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl
end Kernels

variable (k : Type u) [Field k] [Algebra k R] [Module k M] [IsScalarTower k R M]

def toCover : Stable R M ≃ₗ[k] c.stable :=
  commonQuot (Ideal.Quotient.mkₐ k (freeIdeal R M)).toLinearMap
    (c.freePart.mkQ.restrictScalars k)
    (Ideal.Quotient.mkₐ_surjective k (freeIdeal R M)) c.freePart.mkQ_surjective
    (fun z => (c.precisely z).trans (Submodule.Quotient.mk_eq_zero c.freePart).symm)

theorem toCover_at (z : Module.End R M) :
    c.toCover k (Ideal.Quotient.mk (freeIdeal R M) z) = c.freePart.mkQ z :=
  commonQuot_mk (Ideal.Quotient.mkₐ k (freeIdeal R M)).toLinearMap
    (c.freePart.mkQ.restrictScalars k)
    (Ideal.Quotient.mkₐ_surjective k (freeIdeal R M)) c.freePart.mkQ_surjective
    (fun x => (c.precisely x).trans (Submodule.Quotient.mk_eq_zero c.freePart).symm) z

end HigherReconstruction.Periodic.Support.Cover
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.Periodic.Support.Cover.precisely
#print axioms HigherReconstruction.Periodic.Support.Cover.commonQuot
#print axioms HigherReconstruction.Periodic.Support.Cover.commonQuot_mk
#print axioms HigherReconstruction.Periodic.Support.Cover.toCover
#print axioms HigherReconstruction.Periodic.Support.Cover.toCover_at
