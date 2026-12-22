import HigherReconstruction.DiagonalBRTVFlat
import Mathlib.Algebra.Module.Projective
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}



namespace Z2
open DiagonalRect LaurentEvaluateOne
variable {A : Type v} [CommRing A] {p : Periodic A}
    {U V W : Probe A p} {r m : ℤ}
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

namespace Plane
open DiagonalPowerBoxes PointRecovery.Projector
variable {I : Type v} [Fintype I] {d : ℕ}
local notation "O" => R k I
variable {M : Type (max u v)} [AddCommGroup M] [Module (R k I) M]

/-- A degree-zero slice of the graded elimination already proved for
homogeneous projectors recovers ordinary finite projective modules.
No hypothesis on the residue characteristic or singularity is used. -/
theorem split_free (f : (Fin d → O) →ₗ[O] M) (g : M →ₗ[O] (Fin d → O))
    (h : f.comp g = LinearMap.id) : Module.Free O M := by
  have e (x : M) : f (g x) = x := DFunLike.congr_fun h x
  let q := g.comp f
  have a : q.comp q = q := by
    apply LinearMap.ext
    intro v
    exact congrArg g (e (f v))
  let Q : zeroEnd (space O d) := lift q
  obtain ⟨C⟩ := Projector.basis (x:=Q) (idem q a)
  let J := ev O d
  have eq (x : (space O d).obj.part 0) :
      J (join C (take C x)) = g (f (J x)) := by
    change coord _ (join C (take C x)).val = _
    rw [projector]
    exact eval q _
  let F := f.comp (J.toLinearMap.comp (join C))
  have bij : Function.Bijective F := by
    constructor
    · intro x y hxy
      have hx := eq (join C x)
      have hy := eq (join C y)
      rw [back] at hx hy
      have l := J.injective (hx.trans ((congrArg g hxy).trans hy.symm))
      exact (back C x).symm.trans ((congrArg (take C) l).trans (back C y))
    · intro y
      refine ⟨take C (J.symm (g y)),?_⟩
      change f (J (join C (take C (J.symm (g y))))) = y
      rw [eq,J.apply_symm_apply,e,e]
  letI := free C
  exact Module.Free.of_equiv (LinearEquiv.ofBijective F bij)

theorem projective [Module.Projective O M] [Module.Finite O M] : Module.Free O M := by
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R:=O) (M:=M)
  let f := Fintype.linearCombination O s
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (by
    rw [show f = Fintype.linearCombination O s from rfl,Fintype.range_linearCombination,hs])
  exact split_free f g hg

#print axioms split_free
#print axioms projective
end Plane

end Z2
end HigherReconstruction.PointRecovery.Morita
end
