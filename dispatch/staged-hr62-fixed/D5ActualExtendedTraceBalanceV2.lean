import HigherReconstruction.GKExtended
import D5ActualOriginalKMExtendedMoment
import Mathlib.Tactic.Ring

/-! Trace the six literal Extending.Extended relations in their
printed order. At the two outer leaves the relation is negative,
so reverse its sign before telescoping. The moment parameters
themselves are unchanged. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Moment
open Edge
open scoped BigOperators
universe u v
variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {F : Type v} [CommRing F]

theorem nativeActualExtendedTrace_balance (b : Weyl.Vec R) (D : Extended b A)
    (rho : R →+* F) (t : A →+ F)
    (cyc : ∀ a z : A, t (a * z) = t (z * a))
    (scal : ∀ r : R, ∀ a : A, t (r • a) = rho r * t a) :
    rho (actualD5AffineMoment b none) * t (D.E none) +
      ∑ j : Fin 5, rho (actualD5AffineMoment b (some j)) * t (D.E (some j)) = 0 := by
  let m := actualD5AffineMoment b
  have h₀ : t (D.U * D.Z) = rho (m none) * t (D.E none) :=
    (congrArg (fun a : A => t a) D.extra).trans (scal _ _)
  have h₁ : t (D.X u₁ * D.X v₁) = rho (m (some 0)) * t (D.E (some 0)) :=
    (congrArg (fun a : A => t a) D.first).trans (scal _ _)
  have h₂ : t (D.X u₂ * D.X v₂ - D.X v₁ * D.X u₁ - D.Z * D.U) =
      rho (m (some 1)) * t (D.E (some 1)) :=
    (congrArg (fun a : A => t a) D.second).trans (scal _ _)
  have h₃ : t (D.X Edge.plus * D.X qplus + D.X Edge.minus * D.X qminus -
      D.X v₂ * D.X u₂) = rho (m (some 2)) * t (D.E (some 2)) :=
    (congrArg (fun a : A => t a) D.fork).trans (scal _ _)
  have hp : -(D.X qplus * D.X Edge.plus) = (b 3 - b 4) • D.E (some 3) := by
    rw [D.pos, neg_smul, neg_neg]
  have hn : -(D.X qminus * D.X Edge.minus) = (b 3 + b 4) • D.E (some 4) := by
    rw [D.neg, neg_smul, neg_neg]
  have h₄ : t (-(D.X qplus * D.X Edge.plus)) = rho (m (some 3)) * t (D.E (some 3)) :=
    (congrArg (fun a : A => t a) hp).trans (scal _ _)
  have h₅ : t (-(D.X qminus * D.X Edge.minus)) = rho (m (some 4)) * t (D.E (some 4)) :=
    (congrArg (fun a : A => t a) hn).trans (scal _ _)
  change rho (m none) * t (D.E none) + ∑ j : Fin 5, rho (m (some j)) * t (D.E (some j)) = 0
  rw [Fin.sum_univ_five, ← h₀, ← h₁, ← h₂, ← h₃, ← h₄, ← h₅]
  simp only [map_sub, map_add, map_neg, cyc D.Z D.U, cyc (D.X v₁) (D.X u₁),
    cyc (D.X v₂) (D.X u₂), cyc (D.X qplus) (D.X Edge.plus), cyc (D.X qminus) (D.X Edge.minus)]
  ring

#print axioms nativeActualExtendedTrace_balance
end HigherReconstruction.D5ActualAffine
end
