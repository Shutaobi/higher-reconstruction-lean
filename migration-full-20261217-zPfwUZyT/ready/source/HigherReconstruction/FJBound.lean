import HigherReconstruction.FJSummand
import HigherReconstruction.FJQuotient

/-!
# Dimension drops across a regular cotangent direction
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u

variable {S R M Y : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [AddCommGroup Y] [Module S Y]
  [Module R Y] [IsScalarTower S R Y] {n : ℕ}


open Depth

namespace Hyp
variable [IsNoetherianRing S] [IsNoetherianRing R] [IsLocalRing S] [IsLocalRing R] (h : Hyp S R)

theorem residue_drop (hw : h.w ∈ maximalIdeal S)
    (h₂ : h.w ∉ maximalIdeal S * maximalIdeal S)
    (t : Cut h.w (maximalIdeal S) Y) (b : Bound S (n+1) (S ⧸ maximalIdeal S)) :
    Bound R n (R ⧸ maximalIdeal R) := by
  let m := maximalIdeal S
  let e : Slice S m S (S ⧸ m) :=
    ⟨m.subtype,m.mkQ,Subtype.val_injective,m.mkQ_surjective,fun r => by
      change Ideal.Quotient.mk m r = 0 ↔ ∃ y : m, y.val = r
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact ⟨fun u => ⟨⟨r,u⟩,rfl⟩,by rintro ⟨y,rfl⟩;exact y.property⟩⟩
  have hb := h.bound_cut t (bound_step b e)
  obtain ⟨i,p,he⟩ := residue_summand hw h₂ t
  obtain ⟨a⟩ := h.residue_iso
  obtain ⟨j,hj⟩ := h.change (i.comp a.symm.toLinearMap)
  obtain ⟨q,hq⟩ := h.change (a.toLinearMap.comp p)
  letI := Module.Finite.of_surjective t.p t.onto
  letI := Module.Finite.of_restrictScalars_finite S R Y
  refine bound_summand hb j q (LinearMap.ext (fun z => ?_))
  rw [LinearMap.comp_apply,hj,hq,LinearMap.comp_apply,LinearMap.comp_apply,
    show ∀ y, p (i y) = y from fun y => LinearMap.congr_fun he y]
  exact a.apply_symm_apply z

#print axioms residue_drop
end Hyp
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

