import HigherReconstruction.FHSyzygy

/-!
# A finite free resolution stays a resolution after a regular quotient
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u

variable {S R M Y : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [AddCommGroup Y] [Module S Y]
  [Module R Y] [IsScalarTower S R Y] {n : ℕ}


namespace Hyp
variable (h : Hyp S R) (t : Cut h.w M Y) [Module.Finite S M]

include t in
theorem free_cut [Module.Free S M] : Module.Free R Y := by
  let b := Module.Free.chooseBasis S M
  let e := (b.reindex (Fintype.equivFin _)).equivFun.symm
  obtain ⟨q,hq⟩ := h.down (t.p.comp e.toLinearMap)
  have ho := h.surj_next t e.toLinearMap e.surjective q hq
  have hi : Function.Injective q := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := h.surj _ z
    rw [hq,LinearMap.comp_apply] at hz
    obtain ⟨m,hm⟩ := (t.exact_cut _).mp hz
    obtain ⟨y,rfl⟩ := e.surjective m
    exact (h.kernel _).mpr ⟨y,e.injective ((map_smul e _ _).trans hm)⟩
  exact Module.Free.of_equiv (LinearEquiv.ofBijective q ⟨hi,ho⟩)

include t in
theorem bound_cut [IsNoetherianRing S] [IsNoetherianRing R] [IsLocalRing R]
    (b : Bound S n M) : Bound R n Y := by
  induction n generalizing M Y with
  | zero =>
    rw [Bound] at b ⊢
    letI := b
    exact h.free_cut t
  | succ n ih =>
    obtain ⟨m,p,hp⟩ := Module.Finite.exists_fin' S M
    obtain ⟨q,hq⟩ := h.down (t.p.comp p)
    obtain ⟨u⟩ := h.syzygy t p hp q hq
    exact bound_splice (cover q (h.surj_next t p hp q hq))
      (ih u (bound_step b (cover p hp)))

#print axioms free_cut
#print axioms bound_cut
end Hyp
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

