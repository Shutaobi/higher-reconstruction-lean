import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedInnerAffine31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedInnerFactor31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedDoubledMixed31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialJointInverseContinuous31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenEllipsoidRawRead31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualGraftMomentRoundtrip31
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! ARRTW §3.3 in the literal two-level S₂ collar. The parent is the
whole moment-one doubled factor, the child the original retained
all-aerial cluster B. Read the child centre and radius of the actual
open ellipsoids, using the same first-aerial insertion and old rank.
The radius is in the parent gauge; no second normalization by the
moment of the collapsed child centres is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

private theorem cf31A5PublishedChildAffine31 (q a b u : ℝ × ℝ) (r R S : ℝ) (hS : S ≠ 0) :
    R⁻¹ • ((q + r • u) - a) =
      R⁻¹ • ((q + r • b) - a) + (r*S/R) • (S⁻¹ • (u-b)) := by
  have hs : (r*S/R)*S⁻¹ = r/R := by
    simp only [div_eq_mul_inv]
    calc
      r*S*R⁻¹*S⁻¹ = (r*R⁻¹)*(S*S⁻¹) := by ring
      _ = r*R⁻¹ := by rw [mul_inv_cancel₀ hS,mul_one]
  have he : R⁻¹ • (r • (u-b)) = (r*S/R) • (S⁻¹ • (u-b)) := by
    rw [smul_smul,smul_smul,hs,div_eq_mul_inv,mul_comm R⁻¹ r]
  rw [← he,← smul_add]
  congr 1
  rw [smul_sub]
  abel

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

theorem cf31A5AllAerialUnqualifiedPublishedGraft_openRead31
    (z : cf31A5OriginalUnqualifiedGapOpen31 F) (hr : 0 < z.val.2) :
    let A := cf31A5AllAerialFullRetained31 b m
    let B := cf31A5AllAerialInnerBlock31 F
    let hBA : B.val ⊆ A.val := fun _ _ => Finset.mem_univ _
    let v := cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z.val
    let u := cf31A5AllAerialAmbientInnerDoubled31 F ha hAll B
      (cf31A5AllAerialInnerBlock_inside31 F) z.val.1
    let R := cf31ARRTWClusterRadius31 A.val v
    let S := cf31ARRTWClusterRadius31 Finset.univ u
    let c : ℝ × ℝ := (((cfRealExactGroundMark31 F).val : ℝ),(0:ℝ))
    let p := R⁻¹ • ((c + z.val.2 • cf31ARRTWClusterCenter31 Finset.univ u) -
      cf31ARRTWClusterCenter31 A.val v)
    let w := cf31ARRTWOpenEllipsoid31 (cf31A5OriginalUnqualifiedInwardConfig31 F ha hAll z hr)
    cf31ARRTWActualChildGraftStep31 w A B hBA = (p,z.val.2 * S / R) := by
  intro A B hBA v u R S c p w
  let U := cf31A5OriginalUnqualifiedInwardConfig31 F ha hAll z hr
  have eV : cf31DoubleOpenPoint U = v :=
    (cf31A5OriginalUnqualifiedRawDoubled_inwardRead31 F ha hAll z hr).symm
  have hR : 0 < R := by
    change 0 < cf31ARRTWClusterRadius31 A.val v
    rw [← eV]
    exact cf31ARRTWClusterRadius_pos31 A.val A.property _ (cf31DoubleOpenPoint_injective U)
  have hS : 0 < S := cf31A5AllAerialUnqualifiedInnerRadius_pos31 F ha hAll B
    (cf31A5AllAerialInnerBlock_inside31 F) z.val.1 z.property.1
  have eB (i : ↥B.val) : (w B).val i = cf31ARRTWClusterShape31 Finset.univ u i := by
    change (cf31ARRTWOpenEllipsoid31 U B).val i = _
    calc
      _ = cf31ARRTWClusterShape31 B.val v i.val := by rw [cf31ARRTWOpenEllipsoid_rawRead31,eV]
      _ = _ := cf31A5AllAerialUnqualifiedInnerShape_ofPositiveRaw31 F ha hAll B
        (cf31A5AllAerialInnerBlock_inside31 F) z.val hr i
  apply cf31ARRTWActualGraftStep_roundtrip31 w A B hBA p (z.val.2*S/R)
    (div_nonneg (mul_nonneg hr.le hS.le) hR.le)
  intro i
  have hp :=
    cf31ARRTWOpenEllipsoid_rawRead31 U A (⟨i.val,hBA i.property⟩ : ↥A.val)
  change cf31ARRTWActualChildInParent31 A B hBA w i =
    cf31ARRTWClusterShape31 A.val (cf31DoubleOpenPoint U) i.val at hp
  rw [hp,eV,eB]
  change R⁻¹ • (v i.val - cf31ARRTWClusterCenter31 A.val v) =
    p + (z.val.2*S/R) • (S⁻¹ • (u i-cf31ARRTWClusterCenter31 Finset.univ u))
  have hv : v i.val = c + z.val.2 • u i :=
    cf31A5AllAerialUnqualifiedInnerDoubled_affine31 F ha hAll B
      (cf31A5AllAerialInnerBlock_inside31 F) z.val i
  rw [hv]
  exact cf31A5PublishedChildAffine31 c (cf31ARRTWClusterCenter31 A.val v)
    (cf31ARRTWClusterCenter31 Finset.univ u) (u i) z.val.2 R S hS.ne'

#print axioms cf31A5AllAerialUnqualifiedPublishedGraft_openRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
