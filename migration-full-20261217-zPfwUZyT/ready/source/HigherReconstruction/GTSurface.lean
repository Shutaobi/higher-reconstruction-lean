import HigherReconstruction.GSClasses
import Mathlib.Algebra.Module.Torsion

/-!
# Canonical module and even cohomology on an arbitrary hypersurface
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



/-- The scalar ring of a hypersurface is the quotient by the equation,
not the ambient power-series ring. -/
abbrev RingOf (f : S) := S ⧸ Ideal.span {f}

def hyp (f : S) (regular : Function.Injective (f * ·)) : Hyp S (RingOf f) where
  w := f
  reg := regular
  onto := Ideal.Quotient.mk_surjective
  zero := fun x => by
    change Ideal.Quotient.mk (Ideal.span {f}) x = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    exact ⟨fun ⟨y,e⟩ => ⟨y,e.symm⟩,fun ⟨y,e⟩ => ⟨y,e.symm⟩⟩

namespace MF
variable (B : MF S f m n)

theorem torsion : Module.IsTorsionBySet S B.Coker (Ideal.span {f}) := by
  intro x a
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp a.property
  change (a.val : S) • x = 0
  rw [hb,mul_comm,mul_smul,B.kill,smul_zero]

abbrev scalars : Module (RingOf f) B.Coker := B.torsion.module

attribute [local instance] scalars

def frame (regular : Function.Injective (f * ·)) :
    Frame (h:=hyp f regular) B B.Coker := ⟨B.seq regular,rfl⟩

def cokerClasses (K : Type u) [Field K] [Algebra K S] (regular : Function.Injective (f * ·)) :
    Parity.Classes (B.chain K).flip (Stable (RingOf f) B.Coker) :=
  (B.frame regular).classes K

#print axioms hyp
#print axioms scalars
#print axioms cokerClasses
end MF

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

