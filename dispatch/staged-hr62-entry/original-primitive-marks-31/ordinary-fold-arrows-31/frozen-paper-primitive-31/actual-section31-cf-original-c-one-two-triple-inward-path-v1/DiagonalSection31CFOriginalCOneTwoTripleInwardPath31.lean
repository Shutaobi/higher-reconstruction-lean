import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The genuine inward path at either of the two invariant triple
points of the one-aerial/two-ground spherical parent. Here s is its
original side sign, r is the common inward scale, and (u,v) is the
actual half-ellipse parameter. The +r in the height also makes the
approximating configurations strict at the two ends v=0. This source
only constructs the path and its definite sphere; the exact retained
coordinates are read separately from the native normalization. -/
noncomputable section
open Filter Topology
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoInwardDelta31 (u r : ℝ) : ℝ := r*u

def cf31COneTwoInwardHeight31 (v r : ℝ) : ℝ := r*(v+r)

def cf31COneTwoInwardSphereRadicand31 (u v r : ℝ) : ℝ :=
  2-(cf31COneTwoInwardDelta31 u r)^2-4*(cf31COneTwoInwardHeight31 v r)^2

def cf31COneTwoInwardGroundGap31 (s u v r : ℝ) : ℝ :=
  -s*cf31COneTwoInwardDelta31 u r+Real.sqrt (cf31COneTwoInwardSphereRadicand31 u v r)

def cf31COneTwoInwardX31 (s u v r : ℝ) : ℝ :=
  cf31COneTwoInwardDelta31 u r+s*cf31COneTwoInwardGroundGap31 s u v r/2

private theorem cf31COneTwoInwardRadicand_continuous31 (u v : ℝ) :
    Continuous (cf31COneTwoInwardSphereRadicand31 u v) := by
  unfold cf31COneTwoInwardSphereRadicand31 cf31COneTwoInwardDelta31 cf31COneTwoInwardHeight31
  exact (continuous_const.sub ((continuous_id.mul continuous_const).pow 2)).sub
    (continuous_const.mul ((continuous_id.mul (continuous_const.add continuous_id)).pow 2))

theorem cf31COneTwoInwardGroundGap_continuous31 (s u v : ℝ) :
    Continuous (cf31COneTwoInwardGroundGap31 s u v) := by
  unfold cf31COneTwoInwardGroundGap31 cf31COneTwoInwardDelta31
  exact (continuous_const.mul (continuous_id.mul continuous_const)).add
    (Real.continuous_sqrt.comp (cf31COneTwoInwardRadicand_continuous31 u v))

theorem cf31COneTwoInwardGroundGap_zero31 (s u v : ℝ) :
    cf31COneTwoInwardGroundGap31 s u v 0 = Real.sqrt 2 := by
  unfold cf31COneTwoInwardGroundGap31 cf31COneTwoInwardSphereRadicand31
    cf31COneTwoInwardDelta31 cf31COneTwoInwardHeight31
  norm_num

theorem cf31COneTwoInward_originalSphere31 (s u v r : ℝ) (hs : s^2 = 1)
    (hn : 0 ≤ cf31COneTwoInwardSphereRadicand31 u v r) :
    (cf31COneTwoInwardX31 s u v r)^2+2*(cf31COneTwoInwardHeight31 v r)^2+
      (cf31COneTwoInwardGroundGap31 s u v r)^2/2 = 1 := by
  let δ := cf31COneTwoInwardDelta31 u r
  let H := cf31COneTwoInwardHeight31 v r
  let z := Real.sqrt (cf31COneTwoInwardSphereRadicand31 u v r)
  have hz : z^2 = 2-δ^2-4*H^2 := Real.sq_sqrt hn
  change (δ+s*(-s*δ+z)/2)^2+2*H^2+(-s*δ+z)^2/2 = 1
  have hx : δ+s*(-s*δ+z)/2 = δ/2+s*z/2 := by
    calc
      δ+s*(-s*δ+z)/2 = δ-(s^2)*δ/2+s*z/2 := by ring
      _ = δ/2+s*z/2 := by
        rw [hs]
        ring
  rw [hx]
  calc
    _ = δ^2/4+(s^2)*z^2/4+2*H^2+((s^2)*δ^2+z^2)/2 := by ring
    _ = _ := by
      rw [hs]
      linarith only [hz]

theorem cf31COneTwoInward_strictEventually31 (s u v : ℝ) (hs : s^2 = 1) (hv : 0 ≤ v) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      0 < cf31COneTwoInwardHeight31 v r ∧
      0 < cf31COneTwoInwardGroundGap31 s u v r ∧
      (cf31COneTwoInwardX31 s u v r)^2+2*(cf31COneTwoInwardHeight31 v r)^2+
        (cf31COneTwoInwardGroundGap31 s u v r)^2/2 = 1 := by
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  let R := cf31COneTwoInwardSphereRadicand31 u v
  let D := cf31COneTwoInwardGroundGap31 s u v
  have hR : 0 < R 0 := by
    unfold R cf31COneTwoInwardSphereRadicand31 cf31COneTwoInwardDelta31 cf31COneTwoInwardHeight31
    norm_num
  have hD : 0 < D 0 := by
    change 0 < cf31COneTwoInwardGroundGap31 s u v 0
    rw [cf31COneTwoInwardGroundGap_zero31]
    exact Real.sqrt_pos.mpr (by norm_num)
  have eR : {r : ℝ | 0 < R r} ∈ 𝓝 (0:ℝ) :=
    (isOpen_Ioi.preimage (cf31COneTwoInwardRadicand_continuous31 u v)).mem_nhds hR
  have eD : {r : ℝ | 0 < D r} ∈ 𝓝 (0:ℝ) :=
    (isOpen_Ioi.preimage (cf31COneTwoInwardGroundGap_continuous31 s u v)).mem_nhds hD
  have er : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < R r := nhdsWithin_le_nhds eR
  have ed : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < D r := nhdsWithin_le_nhds eD
  filter_upwards [hpos,er,ed] with r hR' hN hD'
  have h : 0 < cf31COneTwoInwardHeight31 v r :=
    mul_pos hR' (add_pos_of_nonneg_of_pos hv hR')
  exact ⟨h,hD',cf31COneTwoInward_originalSphere31 s u v r hs hN.le⟩

#print axioms cf31COneTwoInwardGroundGap_zero31
#print axioms cf31COneTwoInward_originalSphere31
#print axioms cf31COneTwoInward_strictEventually31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
