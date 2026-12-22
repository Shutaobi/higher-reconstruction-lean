import HigherReconstruction.D5GeoStableHom
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Compare the ordinary stable endomorphism quotient and the Hom cokernel
of a finite dual-exact cover. Elaborate the quotient operations before
specializing this slice to the original matrix-factorization frame. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic
universe u

variable {R X P M : Type u} [CommRing R] [AddCommGroup X] [Module R X]
  [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
  [Module.Free R P] [Module.Finite R P]

private def iwCoverCokernelToStable (e : Slice R X P M) (h : e.Extends R) :
    Through.HomCoker X e.i →ₗ[R] Stable R X := by
  let I : Submodule R (Module.End R X) := LinearMap.range (Through.restrict X e.i)
  let q : Module.End R X →ₗ[R] Stable R X :=
    (Ideal.Quotient.mkₐ R (freeIdeal R X)).toLinearMap
  have hk : I ≤ LinearMap.ker q := by
    intro a ha
    apply LinearMap.mem_ker.mpr
    change Ideal.Quotient.mk (freeIdeal R X) a = 0
    exact (stable_zero a).mpr ((Through.via_end a).mp ((Through.range_iff e h a).mp ha))
  exact I.liftQ q hk

private theorem iwCoverCokernelToStable_mk (e : Slice R X P M) (h : e.Extends R) (a : Module.End R X) :
    iwCoverCokernelToStable e h ((LinearMap.range (Through.restrict X e.i)).mkQ a) =
      Ideal.Quotient.mk (freeIdeal R X) a := rfl

private theorem iwCoverCokernelToStable_bijective (e : Slice R X P M) (h : e.Extends R) :
    Function.Bijective (iwCoverCokernelToStable e h) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨a, rfl⟩ := (LinearMap.range (Through.restrict X e.i)).mkQ_surjective z
    have ha : Ideal.Quotient.mk (freeIdeal R X) a = 0 :=
      (iwCoverCokernelToStable_mk e h a).symm.trans hz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (Through.range_iff e h a).mpr ((Through.via_end a).mpr ((stable_zero a).mp ha))
  · intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨(LinearMap.range (Through.restrict X e.i)).mkQ a, iwCoverCokernelToStable_mk e h a⟩

def nativeIWCokerExtOneStableEquiv (e : Slice R X P M) (h : e.Extends R) :
    Stable R X ≃ₗ[R] Through.HomCoker X e.i :=
  (LinearEquiv.ofBijective (iwCoverCokernelToStable e h) (iwCoverCokernelToStable_bijective e h)).symm

theorem nativeIWCokerExtOneStableEquiv_mk (e : Slice R X P M) (h : e.Extends R) (a : Module.End R X) :
    (nativeIWCokerExtOneStableEquiv e h).toEquiv.toFun (Ideal.Quotient.mk (freeIdeal R X) a) =
      (LinearMap.range (Through.restrict X e.i)).mkQ a := by
  let E := LinearEquiv.ofBijective (iwCoverCokernelToStable e h) (iwCoverCokernelToStable_bijective e h)
  change E.symm (Ideal.Quotient.mk (freeIdeal R X) a) = _
  apply E.injective
  rw [E.apply_symm_apply]
  exact (iwCoverCokernelToStable_mk e h a).symm

#print axioms nativeIWCokerExtOneStableEquiv
#print axioms nativeIWCokerExtOneStableEquiv_mk
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre
