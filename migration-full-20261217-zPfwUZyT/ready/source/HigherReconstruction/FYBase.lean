import HigherReconstruction.D5GeoMomentLift
import HigherReconstruction.D5GeoDiskFinite
import HigherReconstruction.D5GeoJetStage
import HigherReconstruction.FPComplete

/-!
# Adic completeness of the actual disk from the diagonal coefficient limit
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}


open PowerSeries

theorem disk_proper (K : Type u) [Field K] : ideal K ≠ ⊤ := by
  intro h
  have a : (1 : Base K) ∈ ideal K ^ 1 := by rw [pow_one,h];trivial
  have z := (coeff_test _ _).mp a 0 (by decide)
  simp at z

theorem disk_adic (K : Type u) [Field K] : IsAdicComplete (ideal K) (Base K) where
  haus' x h := by
    apply PowerSeries.ext
    intro j
    have z := (coeff_test _ _).mp (Jets.smod.mp (h (j+1))) j (Nat.lt_succ_self _)
    simpa only [map_sub,sub_eq_zero] using z
  prec' x h := by
    refine ⟨PowerSeries.mk (fun j => PowerSeries.coeff j (x (j+1))),fun n => ?_⟩
    rw [Jets.smod,coeff_test]
    intro j hj
    rw [map_sub,coeff_mk,sub_eq_zero]
    have z := (coeff_test _ _).mp (Jets.smod.mp (h (Nat.succ_le_of_lt hj))) j
      (Nat.lt_succ_self _)
    rw [map_sub,sub_eq_zero] at z
    exact z.symm

#print axioms disk_proper
#print axioms disk_adic
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

