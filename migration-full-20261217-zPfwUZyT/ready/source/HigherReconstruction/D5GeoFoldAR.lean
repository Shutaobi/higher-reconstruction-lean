import HigherReconstruction.D5GeoFoldActions

/-!
No comparison of odd pieces is an input. Pass from the individual
Booth–IW–local-duality data of §5.2 on the reduced algebra to principal
parts of the unreduced algebra using the quotient map itself.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u
variable {K R S W W' : Type u} [Field K]
    [Ring R] [Algebra K R] [Ring S] [Algebra K S]
    [Ring W] [Algebra K W] [Ring W'] [Algebra K W']
    {X : Fold K R W} {Y : Fold K S W'} {φ : R ≃ₐ[K] S}

open ResidueDual ResidueDual.Series

namespace Dual

variable [Algebra (O K) R] [IsScalarTower K (O K) R]
    [Module.Finite K (R ⧸ atX K R)] (s : Separated K R)

def reduce : Principal K R ≃ₗ[K] Principal K (Red K R) :=
  (Parameter.Quotient.reduction s).restrictScalars K

theorem reduce_left (a : R) (z : Principal K R) :
    reduce s (onPrincipal (LinearMap.mulLeft (O K) a) z) =
    onPrincipal (LinearMap.mulLeft (O K) ((build s).q a)) (reduce s z) :=
  Parameter.Quotient.left (Ideal.Quotient.mkₐ (O K) (torsion K R))
    (Ideal.Quotient.mkₐ_surjective (O K) (torsion K R)) (fun a h => (qzero a).mp h)
    (build s).basis a z

theorem reduce_right (a : R) (z : Principal K R) :
    reduce s (onPrincipal (LinearMap.mulRight (O K) a) z) =
    onPrincipal (LinearMap.mulRight (O K) ((build s).q a)) (reduce s z) :=
  Parameter.Quotient.right (Ideal.Quotient.mkₐ (O K) (torsion K R))
    (Ideal.Quotient.mkₐ_surjective (O K) (torsion K R)) (fun a h => (qzero a).mp h)
    (build s).basis a z

variable (C : ResidueDual.Chart K (Red K R))

def cech : Principal K R ≃ₗ[K] C.H := (reduce s).trans C.cech.symm

theorem cech_left (a : R) (z : Principal K R) :
    cech s C (onPrincipal (LinearMap.mulLeft (O K) a) z) =
      C.lhs ((build s).q a) (cech s C z) := by
  apply C.cech.injective
  rw [C.cleft]
  simp only [cech,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,reduce_left]

theorem cech_right (a : R) (z : Principal K R) :
    cech s C (onPrincipal (LinearMap.mulRight (O K) a) z) =
      C.rhs ((build s).q a) (cech s C z) := by
  apply C.cech.injective
  rw [C.cright]
  simp only [cech,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,reduce_right]

def fromAR (d : ResidueDual.Chart.Duality (build s) C X.actions) : Dual X where
  pair := d.pairing.trans ((cech s C).symm.arrowCongr (LinearEquiv.refl K K))
  left := by
    intro a b z
    change d.pairing (X.actions.left a b) (cech s C z) =
      d.pairing b (cech s C (onPrincipal (LinearMap.mulRight (O K) a) z))
    rw [d.pairing_left,cech_right]
  right := by
    intro a b z
    change d.pairing (X.actions.right b a) (cech s C z) =
      d.pairing b (cech s C (onPrincipal (LinearMap.mulLeft (O K) a) z))
    rw [d.pairing_right,cech_left]

theorem fromAR_formula (d : ResidueDual.Chart.Duality (build s) C X.actions)
    (b : X.B) (z : Principal K R) :
    (fromAR s C d).pair b z = d.pairing b (C.cech.symm (reduce s z)) := rfl

end Dual

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
