import HigherReconstruction.FPCut
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Separated completeness of the literal moment quotient for the scalar ideal
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u v
variable {R : Type u} [CommRing R] {S : Type v} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}



open Filtered Submodule

theorem separated (I : Ideal R) (b : Weyl.Vec R) : IsHausdorff I (A I b) where
  haus' x h := by
    apply closed_zero I b x
    intro n
    apply scalar_le_cut
    simpa only [SModEq.sub_mem,sub_zero] using h n

theorem complete (hb : ∀ i, b i ∈ I) (c : Complete (cut I b)) : IsAdicComplete I (A I b) where
  toIsHausdorff := separated I b
  prec' x h := by
    obtain ⟨z,hz⟩ := c x fun n => scalar_le_cut _ _ n
      (SModEq.sub_mem.mp (h (Nat.le_succ n)).symm)
    refine ⟨z,fun n => ?_⟩
    have a := h (show n ≤ 13*n by omega)
    exact a.trans (SModEq.sub_mem.mpr (cut_le hb n (hz _))).symm

open GenericDoubleRoot Singular Disk
variable {K : Type*} [Field K]

theorem low_arc (c : K) (i : V) : Weyl.diskArc c i ∈ ideal K :=
  Ideal.pow_le_self (by decide : 2 ≠ 0) (low c i)

theorem disk_complete (c : K) : IsAdicComplete (ideal K) (Disk.Quot c) :=
  complete (low_arc c) (complete_quotient _)

#print axioms complete
#print axioms disk_complete
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

