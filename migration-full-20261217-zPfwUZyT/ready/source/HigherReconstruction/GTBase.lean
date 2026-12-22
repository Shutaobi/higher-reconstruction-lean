import HigherReconstruction.GTSurface
import HigherReconstruction.GRQuot

/-!
# The induced map of hypersurface rings is surjective with kernel (t)
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u
variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1200000

variable {f : S}


variable {T : Type u} [CommRing T] [Algebra K S] [Algebra K T] {g : T}
attribute [local instance] MF.scalars

namespace Disk
variable (D : Disk K S T) (eg : D.φ f = g)

abbrev project (K : Type u) [Field K] [Algebra K S] (f : S) : S →ₐ[K] RingOf f :=
  Ideal.Quotient.mkₐ K (Ideal.span {f})

theorem mk_zero (x : S) : project K f x = 0 ↔ ∃ a, x = f*a :=
  by
    change Ideal.Quotient.mk (Ideal.span {f}) x = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    rfl

def onRing (eg : D.φ f = g) : RingOf f →ₐ[K] RingOf g :=
  Ideal.Quotient.liftₐ _ ((project K g).comp D.φ) (fun x hx => by
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [AlgHom.comp_apply,map_mul,eg]
    exact (mk_zero _).mpr ⟨_,rfl⟩)

theorem onRing_mk (x : S) : D.onRing eg (project K f x) = project K g (D.φ x) := rfl

theorem onRing_onto : Function.Surjective (D.onRing eg) := by
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨z,rfl⟩ := D.onto y
  exact ⟨project K f z,rfl⟩

theorem onRing_ker (x : RingOf f) :
    D.onRing eg x = 0 ↔ ∃ y, project K f D.t * y = x := by
  constructor
  · obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    change D.onRing eg (project K f a) = 0 → _
    rw [onRing_mk,mk_zero]
    rintro ⟨b,hb⟩
    obtain ⟨v,rfl⟩ := D.onto b
    have h : D.φ (a - f*v) = 0 := by rw [map_sub,map_mul,eg,hb,sub_self]
    obtain ⟨w,hw⟩ := (D.ker _).mp h
    refine ⟨project K f w,?_⟩
    have h0 : project K f (f*v) = 0 := (mk_zero _).mpr ⟨_,rfl⟩
    rw [←map_mul,hw,map_sub,h0,sub_zero]
    rfl
  · rintro ⟨y,rfl⟩
    rw [map_mul,onRing_mk,D.kill,map_zero,zero_mul]

#print axioms onRing
#print axioms onRing_ker
end Disk

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

