import HigherReconstruction.JXDual

/-!
Equivariance on the dual is forced by the two actual localization actions.
No map on the Matlis target is chosen.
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

theorem read_left (f : l.Hom H) (a : D) :
    letI := reducedScalars φ Q
    l.read res H (f.comp (Loc.onH l.t D (LinearMap.mulLeft R a))) =
      (l.read res H f).comp ((supportChart φ Q res).lhs a) := by
  letI := reducedScalars φ Q
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (Loc.equiv Q.basis l.scalar).surjective v
  rw [l.read_apply,LinearMap.comp_apply,LinearMap.comp_apply]
  change _ = l.read res H f (Cech.left R a (Loc.equiv Q.basis l.scalar w))
  rw [←Loc.lhs,l.read_apply]

theorem read_right (f : l.Hom H) (a : D) :
    letI := reducedScalars φ Q
    l.read res H (f.comp (Loc.onH l.t D (LinearMap.mulRight R a))) =
      (l.read res H f).comp ((supportChart φ Q res).rhs a) := by
  letI := reducedScalars φ Q
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (Loc.equiv Q.basis l.scalar).surjective v
  rw [l.read_apply,LinearMap.comp_apply,LinearMap.comp_apply]
  change _ = l.read res H f (Cech.right R a (Loc.equiv Q.basis l.scalar w))
  rw [←Loc.rhs,l.read_apply]

#print axioms read_left
#print axioms read_right
end CechSupport.Lift
end HigherReconstruction.PeifferBar.Adjoined.Modifying
