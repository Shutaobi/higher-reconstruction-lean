import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenCentredGauge31
import Mathlib.Tactic.Abel

/-! The elementary nested-node overlap in the original ordered doubled
open configuration. In the actual global centered gauge, extracting
the retained child shape in its positive-radius parent and extracting
it directly give the same coordinates. The relative radii multiply.
These are the finite center/Euclidean norm coordinates of ARRTW
§§3.3–3.5; no ratio compares disjoint clusters, and no transition
through a collapsed parent or completed-atlas gluing is asserted. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped BigOperators

def cf31ARRTWClusterCenter31 {J : Type*} (S : Finset J) (z : J → ℝ × ℝ) : ℝ × ℝ :=
  ((∑ j ∈ S, (z j).1) / (S.card : ℝ), (∑ j ∈ S, (z j).2) / (S.card : ℝ))

def cf31ARRTWClusterMoment31 {J : Type*} (S : Finset J) (z : J → ℝ × ℝ) : ℝ :=
  ∑ j ∈ S, let w := z j - cf31ARRTWClusterCenter31 S z
          w.1 ^ 2 + w.2 ^ 2

def cf31ARRTWClusterRadius31 {J : Type*} (S : Finset J) (z : J → ℝ × ℝ) : ℝ :=
  Real.sqrt (cf31ARRTWClusterMoment31 S z)

def cf31ARRTWClusterShape31 {J : Type*} (S : Finset J) (z : J → ℝ × ℝ) (j : J) : ℝ × ℝ :=
  (cf31ARRTWClusterRadius31 S z)⁻¹ • (z j - cf31ARRTWClusterCenter31 S z)

private theorem cf31ARRTWClusterMean_affine31 {J : Type*} (S : Finset J) (z : J → ℝ)
    (a q : ℝ) (hS : S.Nonempty) :
    (∑ j ∈ S, (a + q * z j)) / (S.card : ℝ) =
      a + q * ((∑ j ∈ S, z j) / (S.card : ℝ)) := by
  have hn : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hS)).ne'
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  apply (div_eq_iff hn).mpr
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hn, mul_comm a (S.card : ℝ)]

private theorem cf31ARRTWClusterCenter_affine31 {J : Type*} (S : Finset J) (z : J → ℝ × ℝ)
    (a : ℝ × ℝ) (q : ℝ) (hS : S.Nonempty) :
    cf31ARRTWClusterCenter31 S (fun j => a + q • z j) =
      a + q • cf31ARRTWClusterCenter31 S z := by
  apply Prod.ext
  · exact cf31ARRTWClusterMean_affine31 S (fun j => (z j).1) a.1 q hS
  · exact cf31ARRTWClusterMean_affine31 S (fun j => (z j).2) a.2 q hS

private theorem cf31ARRTWClusterResidual_affine31 {J : Type*} (S : Finset J) (z : J → ℝ × ℝ)
    (a : ℝ × ℝ) (q : ℝ) (hS : S.Nonempty) (j : J) :
    (a + q • z j) - cf31ARRTWClusterCenter31 S (fun i => a + q • z i) =
      q • (z j - cf31ARRTWClusterCenter31 S z) := by
  rw [cf31ARRTWClusterCenter_affine31 S z a q hS, smul_sub]
  abel

private theorem cf31ARRTWClusterRadius_affine31 {J : Type*} (S : Finset J) (z : J → ℝ × ℝ)
    (a : ℝ × ℝ) (q : ℝ) (hS : S.Nonempty) (hq : 0 < q) :
    cf31ARRTWClusterRadius31 S (fun j => a + q • z j) =
      q * cf31ARRTWClusterRadius31 S z := by
  have h : cf31ARRTWClusterMoment31 S (fun j => a + q • z j) =
      q^2 * cf31ARRTWClusterMoment31 S z := by
    unfold cf31ARRTWClusterMoment31
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    dsimp only
    rw [cf31ARRTWClusterResidual_affine31 S z a q hS j]
    let w := z j - cf31ARRTWClusterCenter31 S z
    change (q*w.1)^2 + (q*w.2)^2 = q^2 * (w.1^2 + w.2^2)
    ring
  unfold cf31ARRTWClusterRadius31
  rw [h, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq.le]

private theorem cf31ARRTWClusterShape_affine31 {J : Type*} (S : Finset J) (z : J → ℝ × ℝ)
    (a : ℝ × ℝ) (q : ℝ) (hS : S.Nonempty) (hq : 0 < q) (j : J) :
    cf31ARRTWClusterShape31 S (fun i => a + q • z i) j =
      cf31ARRTWClusterShape31 S z j := by
  let r := cf31ARRTWClusterRadius31 S z
  have h : (q*r)⁻¹ * q = r⁻¹ := by
    by_cases hr : r = 0
    · rw [hr, mul_zero, inv_zero, zero_mul]
    · calc
        (q*r)⁻¹ * q = (q*r)⁻¹ * (q * (r*r⁻¹)) := by rw [mul_inv_cancel₀ hr, mul_one]
        _ = ((q*r)⁻¹*(q*r))*r⁻¹ := by ring
        _ = r⁻¹ := by rw [inv_mul_cancel₀ (mul_ne_zero hq.ne' hr), one_mul]
  unfold cf31ARRTWClusterShape31
  rw [cf31ARRTWClusterRadius_affine31 S z a q hS hq,
    cf31ARRTWClusterResidual_affine31 S z a q hS j, smul_smul, h]

theorem cf31ARRTWOriginalNestedOverlap31 {b n : ℕ} (U : CFConfPlus31 ℝ b n)
    (B C : Finset (CFDoubleLabels31 b n)) (hCB : C ⊆ B) (hC : C.Nonempty)
    (hB : 0 < cf31ARRTWClusterRadius31 B (cf31DoubleOpenPoint (cf31ARRTWOpenCentred U))) :
    let z := cf31DoubleOpenPoint (cf31ARRTWOpenCentred U)
    let r := cf31ARRTWClusterRadius31 B z
    let parent : ↥B → ℝ × ℝ := fun j => cf31ARRTWClusterShape31 B z j.val
    let d : ↥C → ℝ × ℝ := fun j => z j.val
    let v : ↥C → ℝ × ℝ := fun j => parent ⟨j.val, hCB j.property⟩
    let S : Finset (↥C) := Finset.univ
    cf31ARRTWClusterRadius31 S d = r * cf31ARRTWClusterRadius31 S v ∧
      ∀ j : ↥C, cf31ARRTWClusterShape31 S v j = cf31ARRTWClusterShape31 S d j := by
  intro z r parent d v S
  obtain ⟨c, hc⟩ := hC
  have hS : S.Nonempty := ⟨⟨c, hc⟩, Finset.mem_univ _⟩
  let q : ℝ := r⁻¹
  let a : ℝ × ℝ := -(q • cf31ARRTWClusterCenter31 B z)
  have hq : 0 < q := inv_pos.mpr hB
  have hv : v = fun j => a + q • d j := by
    funext j
    change q • (d j - cf31ARRTWClusterCenter31 B z) =
      -(q • cf31ARRTWClusterCenter31 B z) + q • d j
    rw [smul_sub, sub_eq_add_neg, add_comm (q • d j)]
  constructor
  · rw [hv, cf31ARRTWClusterRadius_affine31 S d a q hS hq]
    change _ = r * (r⁻¹ * _)
    rw [← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
  · intro j
    rw [hv]
    exact cf31ARRTWClusterShape_affine31 S d a q hS hq j

#print axioms cf31ARRTWOriginalNestedOverlap31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
