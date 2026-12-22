import HigherReconstruction.FISocle

/-!
# Finite residue dimension over a nonfield excludes a nonzero socle
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {S M N F G X Y Z : Type u} [CommRing S] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N] [AddCommGroup F] [Module S F]
  [AddCommGroup G] [Module S G] [AddCommGroup X] [Module S X]
  [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]


namespace Depth
variable [IsLocalRing S]

theorem field_of_free (h : Module.Free S (S ⧸ maximalIdeal S)) :
    maximalIdeal S = ⊥ := by
  letI := h
  let m := maximalIdeal S
  let k := S ⧸ m
  obtain ⟨b,hb⟩ := Module.projective_lifting_property m.mkQ
    (LinearMap.id : k →ₗ[S] k) m.mkQ_surjective
  have hu : IsUnit (b 1) := by
    by_contra hn
    have he : m.mkQ (b 1) = 1 := LinearMap.congr_fun hb _
    exact one_ne_zero (he.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hn))
  apply bot_unique
  intro x hx
  change x = 0
  apply hu.mul_right_cancel
  rw [zero_mul,←smul_eq_mul,←map_smul,←IsScalarTower.algebraMap_smul (S ⧸ m),
    show algebraMap S (S ⧸ m) x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,zero_smul,map_zero]

theorem no_socle [IsNoetherianRing S] (h : maximalIdeal S ≠ ⊥) {n : ℕ}
    (b : Bound S n (S ⧸ maximalIdeal S)) : ¬HasSocle S :=
  fun hs => h (field_of_free (socle_free hs b))

#print axioms no_socle
end Depth
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

