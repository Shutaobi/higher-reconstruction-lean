import HigherReconstruction.DiagonalSection31CFOriginalARRTWOriginalChildCenterIn31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildGapOpen31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenOrbitEllipsoid31
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Abel

/-! The actual ARRTW §3.2 Eq. (6) ratio on the same labelled open
configuration. It cancels exactly the full parent scale. Its quotient
expression can then serve as the finite chart condition even at zero
child scale, whenever the same-parent center gap stays nonzero. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open private cf31ARRTWClusterRadius_map31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31

variable {b n : ℕ}

/-- Read the published radius of a retained child relative to the
same complete normalized parent, without replacing original leaf
multiplicities in the radius. -/
theorem cf31ARRTWOriginalChildScale_openRatio31 (U : CFConfPlus31 ℝ b n)
    (P B : CF31ARRTWRetainedSubset31 b n) (hBP : B.val ⊆ P.val) :
    let z := cf31DoubleOpenPoint (cf31ARRTWOpenCentred U)
    cf31ARRTWClusterRadius31 B.val z =
      cf31ARRTWClusterRadius31 P.val z *
        cf31ARRTWActualChildScale31 P B hBP (cf31ARRTWOpenEllipsoid31 U) := by
  intro z
  let r := cf31ARRTWClusterRadius31 P.val z
  have hn : B.val.Nonempty := Finset.card_pos.mp (lt_trans Nat.zero_lt_one B.property)
  have hr : 0 < r := cf31ARRTWClusterRadius_pos31 P.val P.property z (cf31DoubleOpenPoint_injective _)
  have h := (cf31ARRTWOriginalNestedOverlap31 U P.val B.val hBP hn hr).1
  have e₀ : cf31ARRTWClusterRadius31 Finset.univ (fun i : ↥B.val => z i.val) =
      cf31ARRTWClusterRadius31 B.val z := by
    let σ : ↥B.val ↪ CFDoubleLabels31 b n := ⟨Subtype.val,Subtype.val_injective⟩
    have e : (Finset.univ : Finset (↥B.val)).map σ = B.val := by
      ext i
      constructor
      · intro hi
        obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hi
        change j.val = i at hj
        exact hj ▸ j.property
      · intro hi
        exact Finset.mem_map.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩
    exact (cf31ARRTWClusterRadius_map31 Finset.univ σ z).symm.trans
      (congrArg (fun C => cf31ARRTWClusterRadius31 C z) e)
  have e₁ : (fun i : ↥B.val => cf31ARRTWClusterShape31 P.val z i.val) =
      cf31ARRTWActualChildInParent31 P B hBP (cf31ARRTWOpenEllipsoid31 U) :=
    funext (fun i => (cf31ARRTWOpenEllipsoid_at31 U P ⟨i.val,hBP i.property⟩).symm)
  exact e₀.symm.trans (h.trans (congrArg
    (fun u : ↥B.val → ℝ × ℝ => r * cf31ARRTWClusterRadius31 Finset.univ u) e₁))

/-- The exact canonical center-gap criterion used by Eq. (6),
with a genuinely separated sibling-center denominator. Both
invariants are read in the centered doubled open configuration. -/
theorem cf31ARRTWOriginalChartRatio6_open31 (U : CFConfPlus31 ℝ b n)
    (P B : CF31ARRTWRetainedSubset31 b n) (hBP : B.val ⊆ P.val)
    (C D : Finset (CFDoubleLabels31 b n)) (hC : C.Nonempty) (hD : D.Nonempty)
    (hCB : C ⊆ B.val) (hDP : D ⊆ P.val) :
    let w := cf31ARRTWOpenEllipsoid31 U
    let z := cf31DoubleOpenPoint (cf31ARRTWOpenCentred U)
    let a := cf31ARRTWChildCenterIn31 B C hCB w
    let d := cf31ARRTWChildCenterIn31 P D hDP w - cf31ARRTWChildCenterIn31 P B.val hBP w
    d ≠ 0 →
    ‖cf31ARRTWClusterCenter31 C z - cf31ARRTWClusterCenter31 B.val z‖ /
      ‖cf31ARRTWClusterCenter31 D z - cf31ARRTWClusterCenter31 B.val z‖ =
        cf31ARRTWActualChildScale31 P B hBP w * ‖a‖ / ‖d‖ := by
  intro w z a d hne
  let V := cf31ARRTWOpenCentred U
  let r := cf31ARRTWClusterRadius31 P.val z
  let s := cf31ARRTWClusterRadius31 B.val z
  let t := cf31ARRTWActualChildScale31 P B hBP w
  have hB : B.val.Nonempty := hC.mono hCB
  have hr : 0 < r := cf31ARRTWClusterRadius_pos31 P.val P.property z (cf31DoubleOpenPoint_injective V)
  have hs : 0 < s := cf31ARRTWClusterRadius_pos31 B.val B.property z (cf31DoubleOpenPoint_injective V)
  have eqScale : s = r*t := cf31ARRTWOriginalChildScale_openRatio31 U P B hBP
  have eqU : cf31ARRTWOpenEllipsoid31 V = w := by
    unfold V cf31ARRTWOpenCentred
    exact cf31ARRTWOpenEllipsoid_act31 _ U
  have h₁ := cf31ARRTWChildCenterIn_open31 V B C hC hCB
  have h₂ := cf31ARRTWChildCenterIn_open31 V P D hD hDP
  have h₃ := cf31ARRTWChildCenterIn_open31 V P B.val hB hBP
  change cf31ARRTWClusterCenter31 C z = cf31ARRTWClusterCenter31 B.val z +
    s • cf31ARRTWChildCenterIn31 B C hCB (cf31ARRTWOpenEllipsoid31 V) at h₁
  change cf31ARRTWClusterCenter31 D z = cf31ARRTWClusterCenter31 P.val z +
    r • cf31ARRTWChildCenterIn31 P D hDP (cf31ARRTWOpenEllipsoid31 V) at h₂
  change cf31ARRTWClusterCenter31 B.val z = cf31ARRTWClusterCenter31 P.val z +
    r • cf31ARRTWChildCenterIn31 P B.val hBP (cf31ARRTWOpenEllipsoid31 V) at h₃
  rw [eqU] at h₁ h₂ h₃
  have num : cf31ARRTWClusterCenter31 C z - cf31ARRTWClusterCenter31 B.val z = s • a := by
    rw [h₁]
    change (cf31ARRTWClusterCenter31 B.val z + s • a)-cf31ARRTWClusterCenter31 B.val z = _
    abel
  have den : cf31ARRTWClusterCenter31 D z - cf31ARRTWClusterCenter31 B.val z = r • d := by
    rw [h₂,h₃]
    change (cf31ARRTWClusterCenter31 P.val z + r • cf31ARRTWChildCenterIn31 P D hDP w) -
      (cf31ARRTWClusterCenter31 P.val z + r • cf31ARRTWChildCenterIn31 P B.val hBP w) = _
    dsimp only [d]
    rw [smul_sub]
    abel
  rw [num,den,norm_smul,norm_smul,Real.norm_of_nonneg hs.le,Real.norm_of_nonneg hr.le,eqScale,mul_assoc]
  exact mul_div_mul_left _ _ hr.ne'

#print axioms cf31ARRTWOriginalChildScale_openRatio31
#print axioms cf31ARRTWOriginalChartRatio6_open31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
