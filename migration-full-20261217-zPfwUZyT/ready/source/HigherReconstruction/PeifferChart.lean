import HigherReconstruction.PeifferMatlis
import HigherReconstruction.PeifferOmegaTransport

/-! # Čech comparison, before duality

Here T is the geometric local base, R the reduced algebra A/A_fl. The
comparison of local cohomology with the Čech principal parts of a chart
is kept separate from the naturality map induced by φ. In particular,
the two geometric local rings need not be identified.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual
open scoped TensorProduct
universe u
variable {k R : Type u} [Field k] [Ring R] [Algebra (O k) R]


variable {A B S : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Algebra k R] [IsScalarTower k (O k) R] [Ring S] [Algebra (O k) S] [Algebra k S]
  [IsScalarTower k (O k) S]

structure Chart (k R : Type u) [Field k] [Ring R] [Algebra (O k) R] where
  T : Type u
  [ring : CommRing T]
  [kAlg : Algebra k T]
  [localBase : IsLocalRing T]
  residue : Function.Surjective (algebraMap k (T ⧸ IsLocalRing.maximalIdeal T))
  H : Type u
  [add : AddCommGroup H]
  [vec : Module k H]
  [carrier : Module T H]
  [tower : IsScalarTower k T H]
  torsion : Matlis.Torsion (IsLocalRing.maximalIdeal T) H
  lhs : R → H →ₗ[T] H
  rhs : R → H →ₗ[T] H
  cech : H ≃ₗ[k] Principal k R
  cleft : ∀ a h, cech (lhs a h) = onPrincipal (k:=k) (LinearMap.mulLeft (O k) a) (cech h)
  cright : ∀ a h, cech (rhs a h) = onPrincipal (k:=k) (LinearMap.mulRight (O k) a) (cech h)

attribute [instance] Chart.ring Chart.kAlg Chart.localBase Chart.add Chart.vec Chart.carrier Chart.tower

namespace Chart
variable (F : Parameter k A R) (G : Parameter k B S) (φ : A ≃ₐ[k] B)
  (C : Chart k R) (D : Chart k S)

/-- Naturality on H¹_J(A); no dual or Hochschild comparison is an input. -/
structure Change where
  tr : C.H ≃ₗ[k] D.H
  left : ∀ a h, tr (C.lhs (F.q a) h) = D.lhs (G.q (φ a)) (tr h)
  right : ∀ a h, tr (C.rhs (F.q a) h) = D.rhs (G.q (φ a)) (tr h)

namespace Change
variable {F G φ C D} (w : Change F G φ C D)

def map : Parameter.LocalMap F G φ where
  loc := C.cech.symm.trans (w.tr.trans D.cech)
  left := by
    intro a x
    obtain ⟨b,rfl⟩ := F.onto a
    obtain ⟨h,rfl⟩ := C.cech.surjective x
    rw [← C.cleft, F.bar_q,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
      C.cech.symm_apply_apply, w.left, D.cleft]
    simp
  right := by
    intro a x
    obtain ⟨b,rfl⟩ := F.onto a
    obtain ⟨h,rfl⟩ := C.cech.surjective x
    rw [← C.cright,F.bar_q,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
      C.cech.symm_apply_apply, w.right, D.cright]
    simp

theorem map_apply (h : C.H) : w.map.loc (C.cech h) = D.cech (w.tr h) := by
  simp [map]

theorem transport (u : Omega k R) (h : C.H) :
    Omega.unwrap (w.map.dual u) (D.cech (w.tr h)) = Omega.unwrap u (C.cech h) := by
  rw [← w.map_apply, w.map.dual_apply]

#print axioms map
#print axioms transport
end Change
end Chart
end HigherReconstruction.ResidueDual

