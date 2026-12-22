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

/-- The exact discriminant for the original centered whole factor.
The displayed coordinate `X` is the upper real position minus the ground
midpoint, not that upper position itself. -/
def cf31COneTwoRadialRadicand31 (δ H : ℝ) : ℝ := 3-2*δ^2-6*H^2

def cf31COneTwoRadialRoot31 (s δ H : ℝ) : ℝ :=
  (2/3:ℝ)*(-s*δ+Real.sqrt (cf31COneTwoRadialRadicand31 δ H))

def cf31COneTwoTripleFaceGroundGap31 : ℝ := 2*Real.sqrt 3/3

theorem cf31COneTwoTripleFaceGroundGap_pos31 : 0 < cf31COneTwoTripleFaceGroundGap31 :=
  div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) (by norm_num)

theorem cf31COneTwoTripleFaceGroundGap_sq31 : cf31COneTwoTripleFaceGroundGap31^2 = (4/3:ℝ) := by
  unfold cf31COneTwoTripleFaceGroundGap31
  calc
    _ = (4/9:ℝ)*(Real.sqrt 3)^2 := by ring
    _ = _ := by
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      norm_num

theorem cf31COneTwoRadialRoot_sphere31 (s δ H : ℝ) (hs : s^2 = 1)
    (hn : 0 ≤ cf31COneTwoRadialRadicand31 δ H) :
    (δ+s*cf31COneTwoRadialRoot31 s δ H/2)^2 + 2*H^2 +
      (cf31COneTwoRadialRoot31 s δ H)^2/2 = 1 := by
  let t := Real.sqrt (cf31COneTwoRadialRadicand31 δ H)
  have ht : t^2 = 3-2*δ^2-6*H^2 := Real.sq_sqrt hn
  change (δ+s*((2/3:ℝ)*(-s*δ+t))/2)^2+2*H^2+((2/3:ℝ)*(-s*δ+t))^2/2 = 1
  have eX : δ+s*((2/3:ℝ)*(-s*δ+t))/2 = (2*δ+s*t)/3 := by
    calc
      _ = δ-s^2*δ/3+s*t/3 := by ring
      _ = _ := by rw [hs]; ring
  rw [eX]
  calc
    _ = δ^2*(4+2*s^2)/9 + t^2*(s^2+2)/9+2*H^2 := by ring
    _ = _ := by rw [hs]; linarith only [ht]

/-- Read the exact positive branch back from a native centered parent.
The branch inequality is an open restriction, not an outcome of choosing
a different absolute ground normalization. -/
theorem cf31COneTwoRadialRoot_read31 (s δ H D : ℝ) (hs : s^2 = 1)
    (hM : (δ+s*D/2)^2+2*H^2+D^2/2 = 1) (hb : 0 ≤ s*δ+(3/2:ℝ)*D) :
    D = cf31COneTwoRadialRoot31 s δ H := by
  have es : (s*δ+(3/2:ℝ)*D)^2 = cf31COneTwoRadialRadicand31 δ H := by
    unfold cf31COneTwoRadialRadicand31
    calc
      _ = 3*((δ+s*D/2)^2+2*H^2+D^2/2)-2*δ^2-6*H^2+
          (s^2-1)*(δ^2-3*D^2/4) := by ring
      _ = _ := by rw [hs,hM]; ring
  have et := (congrArg Real.sqrt es).symm.trans (Real.sqrt_sq hb)
  unfold cf31COneTwoRadialRoot31
  rw [et]
  ring

def cf31COneTwoInwardSphereRadicand31 (u v r : ℝ) : ℝ :=
  cf31COneTwoRadialRadicand31 (cf31COneTwoInwardDelta31 u r) (cf31COneTwoInwardHeight31 v r)

def cf31COneTwoInwardGroundGap31 (s u v r : ℝ) : ℝ :=
  cf31COneTwoRadialRoot31 s (cf31COneTwoInwardDelta31 u r) (cf31COneTwoInwardHeight31 v r)

def cf31COneTwoInwardX31 (s u v r : ℝ) : ℝ :=
  cf31COneTwoInwardDelta31 u r+s*cf31COneTwoInwardGroundGap31 s u v r/2

private theorem cf31COneTwoInwardRadicand_continuous31 (u v : ℝ) :
    Continuous (cf31COneTwoInwardSphereRadicand31 u v) := by
  unfold cf31COneTwoInwardSphereRadicand31 cf31COneTwoRadialRadicand31
    cf31COneTwoInwardDelta31 cf31COneTwoInwardHeight31
  exact (continuous_const.sub (continuous_const.mul ((continuous_id.mul continuous_const).pow 2))).sub
    (continuous_const.mul ((continuous_id.mul (continuous_const.add continuous_id)).pow 2))

theorem cf31COneTwoInwardGroundGap_continuous31 (s u v : ℝ) :
    Continuous (cf31COneTwoInwardGroundGap31 s u v) := by
  change Continuous (fun r : ℝ => (2/3:ℝ)*
    (-s*(r*u)+Real.sqrt (cf31COneTwoInwardSphereRadicand31 u v r)))
  exact continuous_const.mul ((continuous_const.mul (continuous_id.mul continuous_const)).add
    (Real.continuous_sqrt.comp (cf31COneTwoInwardRadicand_continuous31 u v)))

theorem cf31COneTwoInwardGroundGap_zero31 (s u v : ℝ) :
    cf31COneTwoInwardGroundGap31 s u v 0 = cf31COneTwoTripleFaceGroundGap31 := by
  have h : cf31COneTwoRadialRadicand31 0 0 = 3 := by norm_num [cf31COneTwoRadialRadicand31]
  change cf31COneTwoRadialRoot31 s (0*u) (0*(v+0)) = cf31COneTwoTripleFaceGroundGap31
  rw [zero_mul,zero_mul]
  unfold cf31COneTwoRadialRoot31 cf31COneTwoTripleFaceGroundGap31
  rw [h,mul_zero,zero_add]
  ring

theorem cf31COneTwoInward_originalSphere31 (s u v r : ℝ) (hs : s^2 = 1)
    (hn : 0 ≤ cf31COneTwoInwardSphereRadicand31 u v r) :
    (cf31COneTwoInwardX31 s u v r)^2+2*(cf31COneTwoInwardHeight31 v r)^2+
      (cf31COneTwoInwardGroundGap31 s u v r)^2/2 = 1 :=
  cf31COneTwoRadialRoot_sphere31 s (cf31COneTwoInwardDelta31 u r) (cf31COneTwoInwardHeight31 v r) hs hn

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
    unfold R cf31COneTwoInwardSphereRadicand31 cf31COneTwoRadialRadicand31
      cf31COneTwoInwardDelta31 cf31COneTwoInwardHeight31
    norm_num
  have hD : 0 < D 0 := by
    change 0 < cf31COneTwoInwardGroundGap31 s u v 0
    rw [cf31COneTwoInwardGroundGap_zero31]
    exact cf31COneTwoTripleFaceGroundGap_pos31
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

#print axioms cf31COneTwoRadialRoot_sphere31
#print axioms cf31COneTwoRadialRoot_read31
#print axioms cf31COneTwoTripleFaceGroundGap_pos31
#print axioms cf31COneTwoTripleFaceGroundGap_sq31
#print axioms cf31COneTwoInwardGroundGap_zero31
#print axioms cf31COneTwoInward_originalSphere31
#print axioms cf31COneTwoInward_strictEventually31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
