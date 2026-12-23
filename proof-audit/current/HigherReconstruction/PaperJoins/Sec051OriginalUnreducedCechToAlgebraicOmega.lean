import HigherReconstruction.PaperJoins.Sec051SameOriginalUnreducedLoc
import HigherReconstruction.PaperJoins.Sec051SameFrameNativeOmega

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Lift.OriginalReductionPC
open FiniteQuotient FiniteQuotient.Standard D5Contact.Formal.Geometry
open Fibre Fibre.Frame ResidueDual IsLocalRing

universe u
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    {B D : Type u} [Ring B] [Algebra k B] [Ring D] [Algebra k D] [Algebra (O k) D]
    [IsScalarTower k (O k) D] (φ : Stable R M ≃ₐ[k] B) (Q : Parameter k B D)
    (l : Lift φ Q)

/-- The marked Čech carrier of the original stable algebra, not the localization
of its centre and not the dual of the finite quotient. All finite torsion is
left in the source entering map. -/
def unreducedCechToPrincipal51 :
    letI := Module.compHom (Loc.H l.t (Stable R M)) (algebraMap k R)
    Loc.H l.t (Stable R M) ≃ₗ[k] Principal k D := by
  letI := Module.compHom (Loc.H l.t (Stable R M)) (algebraMap k R)
  letI := reducedScalars φ Q
  letI := reducedTower φ Q
  letI := Cech.base k D R
  letI := Cech.tower (k:=k) (R:=D) (T:=R)
  let e : Loc.H l.t (Stable R M) ≃ₗ[R] Principal k D :=
    (originalLoc φ Q l).trans (Loc.equiv Q.basis l.scalar)
  let g : Loc.H l.t (Stable R M) →ₗ[k] Principal k D :=
    { toFun := e
      map_add' := map_add e
      map_smul' := fun c x => by
        change e (algebraMap k R c • x) = c • e x
        rw [map_smul, IsScalarTower.algebraMap_smul] }
  exact LinearEquiv.ofBijective g e.bijective

theorem unreducedCechToPrincipal_fraction51 (n : ℕ) (x : Stable R M) :
    unreducedCechToPrincipal51 φ Q l (Loc.layer l.t (Stable R M) n x) =
      Parameter.slot (k:=k) n (Q.q (φ x)) := by
  letI := reducedScalars φ Q
  letI := Cech.base k D R
  change Loc.equiv Q.basis l.scalar
    (originalLoc φ Q l (Loc.layer l.t (Stable R M) n x)) = _
  rw [originalLoc_layer]
  apply (Loc.equiv Q.basis l.scalar).symm.injective
  rw [LinearEquiv.symm_apply_apply, Loc.inverse_slot]

/-- This is the full algebraic k-dual of the original cokernel. The map on it
is precomposition, with no completeness or continuity imposed on functionals. -/
def omegaOnUnreducedCech51 :
    letI := Module.compHom (Loc.H l.t (Stable R M)) (algebraMap k R)
    Omega k D ≃ₗ[k] (Loc.H l.t (Stable R M) →ₗ[k] k) := by
  letI := Module.compHom (Loc.H l.t (Stable R M)) (algebraMap k R)
  exact Omega.unwrap.trans
    ((unreducedCechToPrincipal51 φ Q l).symm.arrowCongr (LinearEquiv.refl k k))

theorem omegaOnUnreducedCech_fraction51 (w : Omega k D) (n : ℕ) (x : Stable R M) :
    omegaOnUnreducedCech51 φ Q l w (Loc.layer l.t (Stable R M) n x) =
      Omega.unwrap w (Parameter.slot (k:=k) n (Q.q (φ x))) := by
  change Omega.unwrap w (unreducedCechToPrincipal51 φ Q l _) = _
  exact congrArg (Omega.unwrap w) (unreducedCechToPrincipal_fraction51 φ Q l n x)

set_option maxHeartbeats 800000 in
/-- On every original cohomology class z, the two sides are the *opposite*
multiplications on the unreduced numerator: (a w b)(z)=w(b z a). -/
theorem omegaOnUnreducedCech_both51 (a b : Stable R M) (w : Omega k D)
    (z : Loc.H l.t (Stable R M)) :
    omegaOnUnreducedCech51 φ Q l
        (Omega.right (Q.q (φ b)) (Omega.left (Q.q (φ a)) w)) z =
      omegaOnUnreducedCech51 φ Q l w
        (Loc.onH l.t (Stable R M) ((LinearMap.mulLeft R b).comp (LinearMap.mulRight R a)) z) := by
  obtain ⟨n,x,rfl⟩ := Loc.rep l.t (Stable R M) z
  rw [omegaOnUnreducedCech_fraction51, Loc.onH_layer, omegaOnUnreducedCech_fraction51]
  change Omega.unwrap w
      (onPrincipal (LinearMap.mulRight (O k) (Q.q (φ a)))
        (onPrincipal (LinearMap.mulLeft (O k) (Q.q (φ b)))
          (Parameter.slot (k:=k) n (Q.q (φ x)))) ) =
    Omega.unwrap w (Parameter.slot (k:=k) n (Q.q (φ (b * (x * a)))))
  rw [Parameter.slot_apply, Parameter.slot_apply]
  change Omega.unwrap w (Parameter.slot (k:=k) n ((Q.q (φ b) * Q.q (φ x)) * Q.q (φ a))) = _
  simp only [map_mul, mul_assoc]

#print axioms unreducedCechToPrincipal51
#print axioms unreducedCechToPrincipal_fraction51
#print axioms omegaOnUnreducedCech51
#print axioms omegaOnUnreducedCech_both51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Lift.OriginalReductionPC
end
