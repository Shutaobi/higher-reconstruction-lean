import HigherReconstruction.DiagonalRightProbe
import HigherReconstruction.DiagonalRightClosure
import HigherReconstruction.DiagonalResidueRing

/-!
# Actual cohomological shift on representables

A one-place translation changes the sign of D. On Hom out of an arbitrary
probe, the comparison is identity on the underlying maps. This matters
for the many different exterior degrees in Δ/I and for Y[n].
-/

namespace HigherReconstruction.DiagonalRight
noncomputable section
open DiagonalTower DiagonalWeights DiagonalCurved FormalDiagonalHessian DiagonalRect
universe u
variable {A : Type u} [CommRing A] {p : Periodic A}
    {N : Type u} [AddCommGroup N] [Module (Periodic A) N] [Module A N]
    [IsScalarTower A (Periodic A) N] {V W : Object A (Periodic A) N p}

structure IsShift (W V : Object A (Periodic A) N p) : Prop where
  part : ∀ n, W.part n = V.part (n+1)
  neg : W.D = - V.D

namespace IsShift
variable (s : IsShift W V) (X : Probe A p)

include s in
theorem parts (n : ℤ) : homPart X.obj W n = homPart X.obj V (n+1) := by
  apply Submodule.ext
  intro f
  change (∀ m x, x ∈ X.obj.part m → f x ∈ W.part (m+n)) ↔
    (∀ m x, x ∈ X.obj.part m → f x ∈ V.part (m+(n+1)))
  simp only [s.part,add_assoc]

def eqv (n : ℤ) : (hom X.obj W).X n ≃ₗ[A] (hom X.obj V).X (n+1) :=
  LinearEquiv.ofEq _ _ (parts s X n)

def map : Natural (rep W) (suspend (rep V)) where
  atObj T := {
    app n := (eqv s T n).toLinearMap
    comm n x := by
      apply Subtype.ext
      apply LinearMap.ext
      intro y
      change -(((hom T.obj V).d (n+1) (eqv s T n x)).val y) =
        ((hom T.obj W).d n x).val y
      rw [hom_apply,hom_apply,s.neg,twist_succ,LinearMap.neg_apply]
      change -(V.D (x.val y) - -twist n (x.val (T.obj.D y))) = _
      abel }
  natural _ _ _ _ _ _ := rfl

include s in
theorem iso : s.map.Iso := fun T n => (eqv s T n).bijective

include s in
theorem generated (Y : ModuleR (source A p)) : Generated Y (rep W) ↔ Generated Y (rep V) :=
  ⟨fun h => Generated.unshift (Generated.forward s.map s.iso.quasi h),
   fun h => Generated.back s.map s.iso.quasi (Generated.shift h)⟩

end IsShift

open CompletedDiagonalFormal DiagonalResidue MvPowerSeries
variable {k I : Type*} [Field k] [Fintype I] {F : MvPowerSeries I (Periodic k)}
    (h : constantCoeff F = 0)

theorem residue_shift (a : ℤ) : IsShift (residue F h (a+1)) (residue F h a) := by
  constructor
  · intro n
    exact congrArg (barPart k I) (show n+(a+1)=n+1+a by omega)
  · exact (neg_zero).symm

theorem residue_generated (Y : ModuleR (source (Coeff k I) (period * put (difference F))))
    (hY : Generated Y (rep (residue F h 0))) (a : ℤ) :
    Generated Y (rep (residue F h a)) := by
  induction a using Int.induction_on with
  | zero => exact hY
  | succ i ih => exact ((residue_shift h i).generated Y).mpr ih
  | pred i ih =>
    apply ((residue_shift h (-(i:ℤ)-1)).generated Y).mp
    rw [sub_add_cancel]
    exact ih

#print axioms IsShift.map
#print axioms IsShift.iso
#print axioms residue_generated
end
end HigherReconstruction.DiagonalRight
