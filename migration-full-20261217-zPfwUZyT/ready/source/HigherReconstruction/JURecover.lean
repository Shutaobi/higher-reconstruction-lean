import HigherReconstruction.JUDual
import HigherReconstruction.JUScalar

/-!
There is no additional naturality or label assumption in switching to the completed input.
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

namespace CompletedLD
attribute [local instance] dualModule dualTower
variable [IsNoetherianRing R] [Module.Finite R M] [IsAdicComplete (maximalIdeal R) R]
  {φ Q res H}

def restore (d : LD φ Q res H) : Input φ Q res H where
  duality := (compare φ Q).symm.trans d.linear
  right := by
    letI := reducedScalars φ Q
    intro a v
    obtain ⟨v,rfl⟩ := (compare φ Q).surjective v
    change d.linear ((compare φ Q).symm
      (AdicCompletion.map (maximalIdeal R) (inducedBy R D (LinearMap.mulRight R a))
        (compare φ Q v))) = (d.linear ((compare φ Q).symm (compare φ Q v))).comp _
    rw [←compare_natural φ Q,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    exact d.right a v
  left := by
    letI := reducedScalars φ Q
    intro a v
    obtain ⟨v,rfl⟩ := (compare φ Q).surjective v
    change d.linear ((compare φ Q).symm
      (AdicCompletion.map (maximalIdeal R) (inducedBy R D (LinearMap.mulLeft R a))
        (compare φ Q v))) = (d.linear ((compare φ Q).symm (compare φ Q v))).comp _
    rw [←compare_natural φ Q,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    exact d.left a v

theorem restore_forget (d : Input φ Q res H) : restore d.forget = d := by
  have e : (restore d.forget).duality = d.duality := by
    apply LinearEquiv.ext
    intro v
    change d.duality (compare φ Q ((compare φ Q).symm v)) = d.duality v
    rw [LinearEquiv.apply_symm_apply]
  generalize restore d.forget = a at *
  cases a
  cases d
  simp only at e
  cases e
  rfl

theorem forget_restore (d : LD φ Q res H) : (restore d).forget = d := by
  have e : (restore d).forget.duality = d.duality := by
    apply LinearEquiv.ext
    intro v
    change d.duality ((compare φ Q).symm (compare φ Q v)) = d.duality v
    rw [LinearEquiv.symm_apply_apply]
  generalize (restore d).forget = a at *
  cases a
  cases d
  simp only at e
  cases e
  rfl

def equivalent : Input φ Q res H ≃ LD φ Q res H where
  toFun := Input.forget
  invFun := restore
  left_inv := restore_forget
  right_inv := forget_restore

#print axioms restore
#print axioms restore_forget
#print axioms forget_restore
#print axioms equivalent
end CompletedLD
end HigherReconstruction.PeifferBar.Adjoined.Modifying
