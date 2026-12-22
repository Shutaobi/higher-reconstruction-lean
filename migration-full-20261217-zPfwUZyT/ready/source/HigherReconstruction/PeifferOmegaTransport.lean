import HigherReconstruction.PeifferParameter
import HigherReconstruction.PeifferOmegaFrame

/-!
# Functoriality of the canonical coefficient under an arbitrary algebra isomorphism

The local-cohomology comparison is stated as a bimodule comparison on
Čech representatives; neither parameter preservation nor the transport
of any Hochschild class enters this datum.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual
open scoped TensorProduct
universe u
variable {k R : Type u} [Field k] [Ring R] [Algebra (O k) R]


variable {A B S : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Algebra k R] [IsScalarTower k (O k) R] [Ring S] [Algebra (O k) S] [Algebra k S]
  [IsScalarTower k (O k) S]

namespace Parameter

variable (p : Parameter k A R) (r : Parameter k B S) (φ : A ≃ₐ[k] B)

def actions := Omega.actions p.q

def dualFrame : FixedPhi.DualFrame p.actions (O k) R p.I := by
  classical
  exact Omega.frame p.basis p.q p.onto p.g p.scalar

structure LocalMap where
  loc : Principal k R ≃ₗ[k] Principal k S
  left : ∀ (a : R) (z : Principal k R), loc (onPrincipal (k:=k) (LinearMap.mulLeft (O k) a) z) =
    onPrincipal (k:=k) (LinearMap.mulLeft (O k) (p.bar r φ a)) (loc z)
  right : ∀ (a : R) (z : Principal k R), loc (onPrincipal (k:=k) (LinearMap.mulRight (O k) a) z) =
    onPrincipal (k:=k) (LinearMap.mulRight (O k) (p.bar r φ a)) (loc z)

namespace LocalMap

variable {p r φ} (f : LocalMap p r φ)

def dual : Omega k R ≃ₗ[k] Omega k S :=
  (Omega.unwrap.trans (f.loc.arrowCongr (LinearEquiv.refl k k))).trans Omega.unwrap.symm

theorem dual_formula (u : Omega k R) (z : Principal k S) :
    Omega.unwrap (f.dual u) z = Omega.unwrap u (f.loc.symm z) := rfl

theorem dual_apply (u : Omega k R) (z : Principal k R) :
    Omega.unwrap (f.dual u) (f.loc z) = Omega.unwrap u z := by
  rw [dual_formula,LinearEquiv.symm_apply_apply]

theorem natural (u : Omega k R) (a : R →ₗ[O k] R) (b : S →ₗ[O k] S)
    (law : ∀ z, f.loc (onPrincipal a z) = onPrincipal b (f.loc z)) :
    f.dual (Omega.post a u) = Omega.post b (f.dual u) := by
  apply Omega.unwrap.injective
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := f.loc.surjective z
  rw [f.dual_apply]
  change Omega.unwrap u (onPrincipal a x) = Omega.unwrap (f.dual u) (onPrincipal b (f.loc x))
  rw [← law,f.dual_apply]

theorem mapsLeft (u : Omega k R) (a : R) :
    f.dual (Omega.left a u) = Omega.left (p.bar r φ a) (f.dual u) :=
  f.natural u _ _ (f.right a)

theorem mapsRight (u : Omega k R) (a : R) :
    f.dual (Omega.right a u) = Omega.right (p.bar r φ a) (f.dual u) :=
  f.natural u _ _ (f.left a)

def change : FixedPhi.Change p.actions r.actions φ where
  centre := p.centre r φ
  coeff := {
    e := f.dual.toAddEquiv
    left := by
      intro a u
      change f.dual (Omega.left (p.q a) u) = Omega.left (r.q (φ a)) (f.dual u)
      rw [mapsLeft,bar_q]
    right := by
      intro u a
      change f.dual (Omega.right (p.q a) u) = Omega.right (r.q (φ a)) (f.dual u)
      rw [mapsRight,bar_q] }
  kcomm := map_smul f.dual
  ccomm := fun c u => f.mapsLeft u c.val

theorem change_formula (u : Omega k R) (z : Principal k S) :
    Omega.unwrap (f.change.coeff.e u) z = Omega.unwrap u (f.loc.symm z) :=
  f.dual_formula u z

#print axioms dualFrame
#print axioms dual_formula
#print axioms change
end LocalMap
end Parameter
end HigherReconstruction.ResidueDual

