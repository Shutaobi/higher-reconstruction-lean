import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31
import HigherReconstruction.DiagonalSection31CFOriginalDoubledOpenCoordinates31
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Linarith

/-! The ordered direction of a true two-label factor of the original
ARRTW subset product. Its Euclidean gap has constant squared norm two.
Thus the factor's direction uses only a constant denominator, even near
a collision of the two original planar points. This is a coordinate
identity, not a smooth atlas on their topological compactification. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped BigOperators

open private cf31ARRTWOpenClusterToRaw31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31

variable {b n : ℕ}

def cf31ARRTWPairSubset31 (p : CFDoubleOpenPair31 b n) : CF31ARRTWRetainedSubset31 b n :=
  ⟨{p.val.1,p.val.2}, Finset.one_lt_card.mpr
    ⟨p.val.1,Finset.mem_insert_self _ _,p.val.2,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _),p.property⟩⟩

def cf31ARRTWPairFirst31 (p : CFDoubleOpenPair31 b n) : ↥(cf31ARRTWPairSubset31 p).val :=
  ⟨p.val.1,Finset.mem_insert_self _ _⟩

def cf31ARRTWPairSecond31 (p : CFDoubleOpenPair31 b n) : ↥(cf31ARRTWPairSubset31 p).val :=
  ⟨p.val.2,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

private theorem cf31ARRTWPair_univ31 (p : CFDoubleOpenPair31 b n) :
    (Finset.univ : Finset (↥(cf31ARRTWPairSubset31 p).val)) =
      {cf31ARRTWPairFirst31 p,cf31ARRTWPairSecond31 p} := by
  ext j
  constructor
  · intro _
    have h := j.property
    change j.val ∈ ({p.val.1,p.val.2} : Finset (CFDoubleLabels31 b n)) at h
    rcases Finset.mem_insert.mp h with hin | hin
    · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hin))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        (Subtype.ext (Finset.mem_singleton.mp hin))))
  · intro _
    exact Finset.mem_univ _

def cf31ARRTWPairGap31 (p : CFDoubleOpenPair31 b n)
    (w : CF31ARRTWEllipsoid (↥(cf31ARRTWPairSubset31 p).val)) : ℝ × ℝ :=
  w.val (cf31ARRTWPairFirst31 p) - w.val (cf31ARRTWPairSecond31 p)

theorem cf31ARRTWPairGap_radius31 (p : CFDoubleOpenPair31 b n)
    (w : CF31ARRTWEllipsoid (↥(cf31ARRTWPairSubset31 p).val)) :
    radius (cf31ARRTWPairGap31 p w) = 2 := by
  let i := cf31ARRTWPairFirst31 p
  let j := cf31ARRTWPairSecond31 p
  have hne : i ≠ j := by
    intro e
    have e' : i.val = j.val := congrArg (fun u : ↥(cf31ARRTWPairSubset31 p).val => u.val) e
    exact p.property e'
  have hu : (Finset.univ : Finset (↥(cf31ARRTWPairSubset31 p).val)) = {i,j} :=
    cf31ARRTWPair_univ31 p
  have sum_read (f : (↥(cf31ARRTWPairSubset31 p).val) → ℝ) :
      (∑ k, f k) = f i + f j := by
    rw [hu, Finset.sum_pair hne]
  have h₀ : (w.val i).1 + (w.val j).1 = 0 :=
    (sum_read (fun k => (w.val k).1)).symm.trans w.property.1
  have h₁ : (w.val i).2 + (w.val j).2 = 0 :=
    (sum_read (fun k => (w.val k).2)).symm.trans w.property.2.1
  have h₂ : ((w.val i).1^2 + (w.val i).2^2) + ((w.val j).1^2 + (w.val j).2^2) = 1 :=
    (sum_read (fun k => (w.val k).1^2 + (w.val k).2^2)).symm.trans w.property.2.2
  have e₀ : (w.val j).1 = -(w.val i).1 := by linarith only [h₀]
  have e₁ : (w.val j).2 = -(w.val i).2 := by linarith only [h₁]
  change ((w.val i).1-(w.val j).1)*((w.val i).1-(w.val j).1) +
    ((w.val i).2-(w.val j).2)*((w.val i).2-(w.val j).2) = 2
  rw [e₀,e₁] at h₂ ⊢
  nlinarith only [h₂]

def cf31ARRTWPairDirection31 (p : CFDoubleOpenPair31 b n)
    (w : CF31ARRTWEllipsoid (↥(cf31ARRTWPairSubset31 p).val)) : ℝ × ℝ :=
  let d := cf31ARRTWPairGap31 p w
  (d.1 / Real.sqrt 2,d.2 / Real.sqrt 2)

theorem cf31ARRTWPairDirection_unit31 (p : CFDoubleOpenPair31 b n)
    (w : CF31ARRTWEllipsoid (↥(cf31ARRTWPairSubset31 p).val)) :
    cf31ARRTWPairDirection31 p w = cf31UnitPhase (cf31ARRTWPairGap31 p w) := by
  unfold cf31ARRTWPairDirection31 cf31UnitPhase
  rw [cf31ARRTWPairGap_radius31 p w]

private theorem cf31ARRTWOpenPairGap_radius_pos31 (U : CFConfPlus31 ℝ b n)
    (p : CFDoubleOpenPair31 b n) : 0 < radius (cf31DoubleOpenGap U p) := by
  let d := cf31DoubleOpenGap U p
  have h : d ≠ 0 := sub_ne_zero.mpr fun e =>
    p.property (cf31DoubleOpenPoint_injective U e)
  change 0 < d.1*d.1+d.2*d.2
  by_cases e : d.1 = 0
  · have e' : d.2 ≠ 0 := fun q => h (Prod.ext e q)
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _)
      (by simpa only [pow_two] using (sq_pos_of_ne_zero e'))
  · exact add_pos_of_pos_of_nonneg
      (by simpa only [pow_two] using (sq_pos_of_ne_zero e)) (mul_self_nonneg _)

theorem cf31ARRTWOpenPairDirection31 (U : CFConfPlus31 ℝ b n)
    (p : CFDoubleOpenPair31 b n) :
    cf31ARRTWPairDirection31 p (cf31ARRTWOpenEllipsoid31 U (cf31ARRTWPairSubset31 p)) =
      cf31UnitPhase (cf31DoubleOpenGap U p) := by
  let B := cf31ARRTWPairSubset31 p
  let i := cf31ARRTWPairFirst31 p
  let j := cf31ARRTWPairSecond31 p
  let z := cf31DoubleOpenPoint U
  let r := cf31ARRTWClusterRadius31 B.val z
  have hr : 0 < r := cf31ARRTWClusterRadius_pos31 B.val B.property z (cf31DoubleOpenPoint_injective U)
  have hRead (a : ↥B.val) : (cf31ARRTWOpenEllipsoid31 U B).val a =
      r⁻¹ • (z a.val - cf31ARRTWClusterCenter31 B.val z) :=
    (cf31ARRTWOpenEllipsoid_at31 U B a).trans
      (cf31ARRTWOpenClusterToRaw31 U B.val ⟨a.val,a.property⟩ a.val)
  have hGap : cf31ARRTWPairGap31 p (cf31ARRTWOpenEllipsoid31 U B) =
      r⁻¹ • cf31DoubleOpenGap U p := by
    change (cf31ARRTWOpenEllipsoid31 U B).val i - (cf31ARRTWOpenEllipsoid31 U B).val j = _
    rw [hRead i,hRead j,← smul_sub]
    apply congrArg (fun v : ℝ × ℝ => r⁻¹ • v)
    change (z p.val.1 - cf31ARRTWClusterCenter31 B.val z) -
      (z p.val.2 - cf31ARRTWClusterCenter31 B.val z) = z p.val.1 - z p.val.2
    abel
  rw [cf31ARRTWPairDirection_unit31, hGap]
  exact cf31UnitPhase_pos_smul r⁻¹ (inv_pos.mpr hr) _
    (cf31ARRTWOpenPairGap_radius_pos31 U p)

#print axioms cf31ARRTWPairSubset31
#print axioms cf31ARRTWPairGap_radius31
#print axioms cf31ARRTWPairDirection_unit31
#print axioms cf31ARRTWOpenPairDirection31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
