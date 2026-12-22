import HigherReconstruction.NQTakahashi
import HigherReconstruction.KEFrame

/-!
# §4.1: detect the actual module using the selected representative

A chosen MF cover of ΓM need not have cokernel literally M.
Nor does the enhanced comparison have to preserve a separately
chosen H⁰ mark. Nonvanishing alone is enough, and is independent
of either choice. M can have free summands; Λ is not assumed
to be a noncommutative resolution.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open Periodic.Cat Periodic.Cat.DG
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000
variable {k R M V : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [AddCommGroup V] [Module R V] [Module.Finite R V]

namespace FreeComponent
variable {K : Cat.Perfect.{0,1} k} {e : V ≃ₗ[R] (R × M)} (r : FreeComponent K e)

def readObject : Stable R M ≃ₗ[k] r.sg.G.space k (r.Γ M) (r.Γ M) 0 := by
  let a := (actual (T:=R) (M:=M) k).toLinearEquiv
  let f := (fullH0 ((C R M).data k)).symm
  let b := LinearEquiv.ofBijective (r.booth.xi.onH 0) (r.booth.comparison 0 le_rfl)
  exact (((a.trans f).trans b).trans (r.comparisonAt.target.equiv 0)).trans
    (r.sg.B.cohom (r.Γ M) (r.Γ M) 0)

variable {ρ : Cat.Rep k R r.sg.O}

def selectedComparison (s : ρ.StableEnd r.sg.G) :
    Stable R M ≃ₗ[k] Stable R (ρ.T (r.Γ M)) :=
  (r.readObject.trans (s (r.Γ M))).trans ((ρ.freeCover (r.Γ M)).toCover k).symm

theorem object_live [IsLocalRing R] (s : ρ.StableEnd r.sg.G)
    (non : ¬Module.Free R M) : ¬Module.Free R (ρ.T (r.Γ M)) := by
  intro h
  let q := r.selectedComparison s
  have z := (Modifying.Tak.zero_iff_free R (ρ.T (r.Γ M))).mpr h
  apply non
  apply (Modifying.Tak.zero_iff_free R M).mp
  apply q.injective
  rw [map_zero]
  exact (one_mul (q 1)).symm.trans (by rw [z]; simp)

theorem column_live [IsNoetherianRing R] [IsLocalRing R] (s : ρ.StableEnd r.sg.G) (t : ρ.Takahashi r.sg.G)
    (non : ¬Module.Free R M) : ¬Module.Free R (ρ.T (r.f r.Q)) :=
  Cat.Rep.nonfree_iso t r.reduced (r.object_live s non)

end FreeComponent
end HigherReconstruction.PeifferBar.Adjoined
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.PeifferBar.Adjoined.FreeComponent.readObject
#print axioms HigherReconstruction.PeifferBar.Adjoined.FreeComponent.selectedComparison
#print axioms HigherReconstruction.PeifferBar.Adjoined.FreeComponent.object_live
#print axioms HigherReconstruction.PeifferBar.Adjoined.FreeComponent.column_live
