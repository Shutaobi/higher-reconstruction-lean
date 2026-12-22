import HigherReconstruction.JWBoth
import HigherReconstruction.JVMarked
import HigherReconstruction.JUDual

/-!
Transport the dual by precomposition with the inverse denominator comparison.
The injective module, R-action and marked disk remain unchanged.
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

abbrev Space := letI := reducedScalars φ Q; Loc.H l.t D

abbrev Hom := l.Space →ₗ[R] H.E

def read : l.Hom H ≃ₗ[R] Dual φ Q res H := by
  letI := reducedScalars φ Q
  letI := Cech.base k D R
  exact (Loc.equiv Q.basis l.scalar).arrowCongr (LinearEquiv.refl R H.E)

theorem read_apply (f : l.Hom H) :
    letI := reducedScalars φ Q
    ∀ v : l.Space, l.read res H f (Loc.equiv Q.basis l.scalar v) = f v := by
  letI := reducedScalars φ Q
  intro v
  change f ((Loc.equiv Q.basis l.scalar).symm (Loc.equiv Q.basis l.scalar v)) = f v
  rw [LinearEquiv.symm_apply_apply]

theorem read_slot (f : l.Hom H) :
    letI := reducedScalars φ Q
    ∀ (n : ℕ) (x : D), l.read res H f (Parameter.slot (k:=k) n x) = f (Loc.layer l.t D n x) := by
  letI := reducedScalars φ Q
  intro n x
  change f ((Loc.equiv Q.basis l.scalar).symm (Parameter.slot (k:=k) n x)) = _
  rw [Loc.inverse_slot]

#print axioms read
#print axioms read_apply
#print axioms read_slot
end CechSupport.Lift
end HigherReconstruction.PeifferBar.Adjoined.Modifying
