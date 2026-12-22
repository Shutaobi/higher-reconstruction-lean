import HigherReconstruction.DiagonalBRTVNativeAcyclicProjectiveCycleMapLift31
import HigherReconstruction.DiagonalBRTVNativeOneSlotHomDelta31
import HigherReconstruction.DiagonalBRTVActualBoundedAcyclicHomotopy31

/-! Correct the highest nonzero component of a degree-zero cycle
from a projective source term into the actual acyclic target.
This single native homotopy slot does not affect higher components. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalEnriched (Acyclic)
universe u
variable {R : Type u} [CommRing R] {P A : BoundedCoh R}

private theorem nativeOneSlotCastCancel31 (A : BoundedCoh R) {i j : ℤ} (e : i = j)
    (x : A.cochain.X j) : castComponent A e (castComponent A e.symm x) = x := by
  cases e
  rfl

theorem boundedAcyclic_oneSlotCancelTop31 (hA : Acyclic A.cochain)
    (j : ℤ) (hp : Module.Projective R (P.cochain.X j))
    (f : Homogeneous P A 0) (hf : delta 0 f = 0) (hNext : f (j+1) = 0) :
    ∃ h : Homogeneous P A (-1), delta (-1) h j = f j ∧
      ∀ i, j < i → delta (-1) h i = 0 := by
  letI : Module.Projective R (P.cochain.X j) := hp
  have hCycle (x : P.cochain.X j) : A.cochain.d j (f j x) = 0 := by
    calc
      A.cochain.d j (f j x) = f (j+1) (P.cochain.d j x) := (delta_zero_iff f).mp hf j x
      _ = (0 : P.cochain.X (j+1) →ₗ[R] A.cochain.X (j+1)) (P.cochain.d j x) :=
        congrArg (fun z : P.cochain.X (j+1) →ₗ[R] A.cochain.X (j+1) => z (P.cochain.d j x)) hNext
      _ = 0 := LinearMap.zero_apply _
  let e := boundedAcyclicHomotopy_target31 j
  let b : P.cochain.X j →ₗ[R] A.cochain.X (target j (-1)+1) :=
    (castComponent A e.symm).comp (f j)
  have hb (x : P.cochain.X j) : A.cochain.d (target j (-1)+1) (b x) = 0 := by
    change A.cochain.d (target j (-1)+1) (castComponent A e.symm (f j x)) = 0
    rw [castComponent_d,hCycle,map_zero]
  obtain ⟨v,hv⟩ := boundedAcyclic_liftProjectiveCycleMap31 A hA (target j (-1)) b hb
  refine ⟨nativeOneSlotHom31 (P:=P) (A:=A) (-1) j v, ?_,?_⟩
  · apply LinearMap.ext
    intro x
    rw [nativeOneSlotHom_delta_at31,hv]
    change castComponent A e (castComponent A e.symm (f j x)) = f j x
    exact nativeOneSlotCastCancel31 A e (f j x)
  · intro i hi
    apply LinearMap.ext
    intro x
    exact nativeOneSlotHom_delta_off31 (P:=P) (A:=A) (n:=(-1:ℤ)) (j:=j) (i:=i)
      v (by omega) (by omega) x

#print axioms boundedAcyclic_oneSlotCancelTop31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
