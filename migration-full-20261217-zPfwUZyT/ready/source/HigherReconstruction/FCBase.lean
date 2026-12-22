import HigherReconstruction.FCMap

/-!
# Residue-field evaluation detects the bottom of the mapping-cone argument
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


namespace Slice
variable (e : Slice S N F M)

theorem retract_proj [Module.Projective S M] : ∃ a : F →ₗ[S] N, ∀ n, a (e.i n) = n := by
  obtain ⟨b,hb⟩ := Module.projective_lifting_property e.p LinearMap.id e.onto
  have eq (y) : e.p (b y) = y := LinearMap.congr_fun hb _
  obtain ⟨a,ha⟩ := e.factor (LinearMap.id - b.comp e.p) (fun x => by
    rw [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub,eq,sub_self])
  exact ⟨a,fun n => e.inj (by rw [ha,LinearMap.sub_apply,LinearMap.id_apply,
    LinearMap.comp_apply,e.zero,map_zero,sub_zero])⟩

theorem proj_ext [Module.Projective S M] : e.Extends X := by
  intro v
  obtain ⟨a,ha⟩ := e.retract_proj
  exact ⟨v.comp a,fun n => by rw [LinearMap.comp_apply,ha]⟩
end Slice

namespace Cut
variable {x : S} (t : Cut x M X) (e : Slice S N F M) [IsLocalRing S]

theorem bottom (hx : x ∈ maximalIdeal S)
    [Module.Projective S (LinearMap.ker (t.p.comp e.p))] :
    e.Extends (S ⧸ maximalIdeal S) := by
  intro v
  obtain ⟨b,hb⟩ := (t.start e).proj_ext v
  refine ⟨-(b.comp (LinearMap.inr S N F)),fun n => ?_⟩
  have h : b (x • n,-e.i n) = v n := hb n
  have eq : (x • n,-e.i n) = x • (n,(0:F)) - ((0:N),e.i n) := by
    apply Prod.ext
    · simp
    · simp
  have hz (a : S ⧸ maximalIdeal S) : x • a = 0 := by
    rw [←IsScalarTower.algebraMap_smul (S ⧸ maximalIdeal S),
      show algebraMap S (S ⧸ maximalIdeal S) x = 0 from (Ideal.Quotient.eq_zero_iff_mem).mpr hx,
      zero_smul]
  rw [eq,map_sub,map_smul,hz,zero_sub] at h
  exact h

#print axioms Slice.retract_proj
#print axioms bottom
end Cut
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

