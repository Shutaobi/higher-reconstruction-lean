import HigherReconstruction.DiagonalBRTVNativeFreeCoverStalkNegOneQPerfIso31
import HigherReconstruction.FDStrict
import HigherReconstruction.FDFree

/-! The existing exact-slice depth step applies to the very same
coherent kernel used by the original qPerf syzygy roof. Only the
given regular-list prefix on the base and its specified tail on M
are used; no new depth bound or MCM cover is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open FiniteQuotient.Recognition.Periodic
universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

theorem actualNativeFreeCoverKernelWeakCons31 (M : Coh R) {m : ℕ}
    (p : (Fin m → R) →ₗ[R] M.M) (hp : Function.Surjective p)
    (y : R) (l : List R) (hM : Depth.Weak M.M l)
    (hR : Depth.Weak R (y :: l)) :
    Depth.Weak (actualNativeFreeCoverKernel31 M p).M (y :: l) := by
  change Depth.Weak (LinearMap.ker p : Type u) (y :: l)
  exact Depth.step (cover p hp) y l hM (Depth.free (F:=Fin m → R) (y :: l) hR)

#print axioms actualNativeFreeCoverKernelWeakCons31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
