import HigherReconstruction.JXBoth

/-!
The external input now has the literal Ext completion and the actual cokernel
of localization, with its contravariant endomorphism action. No Čech slots,
choice of syzygy lifts, uncompleted isomorphism or bimodule result appear in it.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open FiniteQuotient FiniteQuotient.Standard D5Contact.Formal.Geometry
open Fibre Fibre.Frame Odd Odd.ExtTwo Odd.ExtTwo.Free ResidueDual IsLocalRing
universe u
set_option maxRecDepth 4800
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  {B D : Type u} [Ring B] [Algebra k B] [Ring D] [Algebra k D] [Algebra (O k) D]
  [IsScalarTower k (O k) D] (φ : Stable R M ≃ₐ[k] B) (Q : Parameter k B D)
  (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
  (H : Matlis.Hull.Witness k R)

namespace CechSupport.Lift
open CompletedLD
attribute [local instance] dualModule dualTower
variable {φ Q} (l : Lift φ Q)

/-- The concrete local duality conclusion after a one-element Čech calculation.
The naturality square is asked on R-linear endomorphisms of the given D. -/
structure LocalDual where
  duality : Target φ Q ≃ₗ[R] l.Hom H
  natural : letI := reducedScalars φ Q
            ∀ (u : Module.End R D) (v : Target φ Q),
              duality (inducedCompleted R D (maximalIdeal R) u v) =
                (duality v).comp (Loc.onH l.t D u)

/-- The named theorem at i=1 for this ring and with normalized dualizing complex R[3],
combined with support invariance and the ordinary one-element Čech calculation.
Its application requires finite D and the actual support equality, not rad(t)=m. -/
abbrev Stacks :=
  letI := reducedScalars φ Q
  Module.Finite R D →
  (Module.annihilator R D ⊔ Ideal.span {l.t}).radical =
    (Module.annihilator R D ⊔ maximalIdeal R).radical →
  l.LocalDual H

namespace LocalDual
variable {l H} (d : l.LocalDual H)

def completed : CompletedLD.Input φ Q res H where
  duality := d.duality.trans (l.read res H)
  right := by
    letI := reducedScalars φ Q
    intro a v
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,d.natural]
    exact l.read_right res H _ a
  left := by
    letI := reducedScalars φ Q
    intro a v
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,d.natural]
    exact l.read_left res H _ a

variable [IsNoetherianRing R] [Module.Finite R M] [IsAdicComplete (maximalIdeal R) R]

theorem fraction (v : ExtTarget φ Q) :
    letI := reducedScalars φ Q
    ∀ (n : ℕ) (x : D), (d.completed res).localInput.ld v (Parameter.slot (k:=k) n x) =
      d.duality (AdicCompletion.of (maximalIdeal R) (ExtTarget φ Q) v) (Loc.layer l.t D n x) := by
  letI := reducedScalars φ Q
  intro n x
  exact l.read_slot res H _ n x

end LocalDual

def applyCitation [IsNoetherianRing R] [Module.Finite R M] (s : l.Stacks H) :
    l.LocalDual H :=
  s (CompletedLD.reduced_finite φ Q) l.radical

#print axioms Stacks
#print axioms LocalDual.completed
#print axioms LocalDual.fraction
#print axioms applyCitation
end CechSupport.Lift
end HigherReconstruction.PeifferBar.Adjoined.Modifying
