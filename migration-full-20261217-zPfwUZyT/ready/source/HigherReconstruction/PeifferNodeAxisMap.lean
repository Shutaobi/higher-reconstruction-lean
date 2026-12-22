import HigherReconstruction.PeifferNodeFour
import HigherReconstruction.PeifferNodeIsolated

/-! # The residual power series in the named fourth coordinate

No continuity is assumed in the uniqueness statement: successive
subtractions of C(a) show that the difference is divisible by every
power of the designated target coordinate. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open MvPowerSeries FormalCoordinateErasure
universe u
variable {k I : Type u} [Field k]

theorem line_unique {i : I} (f g : O k →+* MvPowerSeries I k)
    (c : ∀ a, f (PowerSeries.C a) = g (PowerSeries.C a))
    (x : f PowerSeries.X = X i) (y : g PowerSeries.X = X i) : f = g := by
  have div (n : ℕ) (a : O k) : X i ^ n ∣ f a - g a := by
    induction n generalizing a with
    | zero => rw [pow_zero];exact one_dvd _
    | succ n ih =>
      obtain ⟨t,ht⟩ := PowerSeries.X_dvd_iff.mpr
        (show PowerSeries.constantCoeff (a - PowerSeries.C (PowerSeries.constantCoeff a)) = 0
          by simp)
      obtain ⟨z,hz⟩ := ih t
      refine ⟨z,?_⟩
      have e := sub_eq_iff_eq_add.mp ht
      conv_lhs => rw [e]
      rw [map_add,map_add,map_mul,map_mul,c,x,y,add_sub_add_right_eq_sub,
        ←mul_sub,hz,pow_succ',mul_assoc]
  apply RingHom.ext
  intro a
  apply sub_eq_zero.mp
  apply MvPowerSeries.ext
  intro m
  rw [map_zero]
  exact MvPowerSeries.X_pow_dvd_iff.mp (div (m i + 1) a) m (Nat.lt_succ_self _)

namespace Marking
variable [Fintype I] [DecidableEq I] {b : I → MvPowerSeries I k} (m : Marking b)

def disk : Residual.Disk k ≃ₐ[k] MvPowerSeries I k := step (chartU k) m.e

theorem disk_w : m.disk PowerSeries.X = X (m.e (sq k)) := step_X _ _
theorem disk_u : m.disk (PowerSeries.C PowerSeries.X) = X (m.e (y k)) :=
  step_inner _ _ (step_X (chartV k) (Equiv.refl _))
theorem disk_v : m.disk (PowerSeries.C (PowerSeries.C PowerSeries.X)) = -X (m.e (z k)) :=
  step_neg _ _ (step_neg (chartV k) (Equiv.refl _) (chartV_X k))
theorem disk_s : m.disk (Sing.baseLine PowerSeries.X) = X (m.e (s k)) :=
  step_inner _ _ (step_inner (chartV k) (Equiv.refl _) (chartV_CX k))

def project := ({m.e (sq k),m.e (y k),m.e (z k)} : Finset I)
omit [Fintype I] in
theorem away : m.e (s k) ∉ m.project := by simp [project,s,sq,y,z]

theorem erase_line (a : O k) :
    erase m.project (m.disk (Sing.baseLine a)) = m.disk (Sing.baseLine a) := by
  let f := m.disk.toRingHom.comp Sing.baseLine
  have hc (t : k) : f (PowerSeries.C t) = C t := by
    rw [MvPowerSeries.c_eq_algebraMap,← m.disk.commutes,
      PowerSeries.algebraMap_apply (R:=k) (A:=Triple k),
      PowerSeries.algebraMap_apply (R:=k) (A:=PowerSeries (O k)),
      PowerSeries.algebraMap_apply (R:=k) (A:=O k)]
    rfl
  have x : f PowerSeries.X = X (m.e (s k)) := m.disk_s
  have u := line_unique ((erase m.project).comp f) f
    (fun t => by rw [RingHom.comp_apply,hc,erase_C])
    (by rw [RingHom.comp_apply,x,erase_X,if_neg m.away]) x
  exact DFunLike.congr_fun u a

#print axioms line_unique
#print axioms erase_line
end Marking
end HigherReconstruction.ResidueDual.Node.Chart

