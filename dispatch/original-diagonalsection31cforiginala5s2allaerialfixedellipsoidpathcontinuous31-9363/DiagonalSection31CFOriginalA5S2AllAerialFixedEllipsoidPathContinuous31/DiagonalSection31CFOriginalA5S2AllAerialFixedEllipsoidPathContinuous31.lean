import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialFixedEllipsoidPath31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureProject31
import Batteries.Tactic.OpenPrivate

/-! Continuity of the genuine fixed-inner/fixed-outer S₂ scale path
into the original all-subset ellipsoid product. All radii used on
this path are the same as in its moment-one construction. This is not
a joint corner chart or a differentiability assertion. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped BigOperators Topology Classical
open private cf31A5AllAerialRawDoubledCollar_continuous31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialMixedEllipsoidExtension31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (x : (cfRealNearInner31 F h).X (K:=ℝ)) (y : (cfRealNearOuter31 F h).X (K:=ℝ))

private theorem cf31A5AllAerialMixedIntervalCoord_continuous31
    (hAll : F.aerials = Finset.univ) (S : CF31ARRTWRetainedSubset31 b m)
    (hM : ∃ i : ↥S.val, cf31A5AllAerialCollarClusterLabel31 F i.val ∧
      ∃ j : {k : Fin m // k ∉ F.grounds}, .inr (.inr j.val) ∈ S.val)
    (δ : ℝ)
    (gaps : ∀ r : ℝ, 0 < r → r < δ → cf31A5AllAerialCollarAdmissible31 F h x y r)
    (j : ↥S.val) :
    Continuous (fun r : Set.Ico (0:ℝ) δ => cf31A5AllAerialMixedEllipsoidExtension31 F h x y S j r.val) := by
  let v (i : CFDoubleLabels31 b m) (r : Set.Ico (0:ℝ) δ) :=
    cf31A5AllAerialRawDoubledCollar31 F h x y r.val i
  let c (r : Set.Ico (0:ℝ) δ) :=
    cf31ARRTWClusterCenter31 S.val (fun i => v i r)
  let d (i : CFDoubleLabels31 b m) (r : Set.Ico (0:ℝ) δ) := v i r - c r
  let η (r : Set.Ico (0:ℝ) δ) := cf31ARRTWClusterRadius31 S.val (fun i => v i r)
  have hv (i : CFDoubleLabels31 b m) : Continuous (v i) :=
    (cf31A5AllAerialRawDoubledCollar_continuous31 F h x y i).comp continuous_subtype_val
  have hc₁ : Continuous (fun r => (c r).1) :=
    (continuous_finset_sum S.val (fun i _ => (hv i).fst)).div_const (S.val.card : ℝ)
  have hc₂ : Continuous (fun r => (c r).2) :=
    (continuous_finset_sum S.val (fun i _ => (hv i).snd)).div_const (S.val.card : ℝ)
  have hc : Continuous c := hc₁.prodMk hc₂
  have hd (i : CFDoubleLabels31 b m) : Continuous (d i) := (hv i).sub hc
  have hη : Continuous η := Real.continuous_sqrt.comp
    (continuous_finset_sum S.val (fun i _ => ((hd i).fst.pow 2).add ((hd i).snd.pow 2)))
  have hη_ne (r : Set.Ico (0:ℝ) δ) : η r ≠ 0 :=
    (cf31A5AllAerialMixedCollarRadius_pos31 F h x y hAll S hM r.val r.property.1
      (fun hp => gaps r.val hp r.property.2)).ne'
  have hA : Continuous (fun r => (d j.val r).1 / η r) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    exact (hd j.val).fst.continuousAt.div hη.continuousAt (hη_ne r)
  have hB : Continuous (fun r => (d j.val r).2 / η r) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    exact (hd j.val).snd.continuousAt.div hη.continuousAt (hη_ne r)
  have eq : (fun r : Set.Ico (0:ℝ) δ => cf31A5AllAerialMixedEllipsoidExtension31 F h x y S j r.val) =
      fun r => ((d j.val r).1 / η r,(d j.val r).2 / η r) := by
    funext r
    apply Prod.ext
    · change (η r)⁻¹*(d j.val r).1 = (d j.val r).1 / η r
      exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
    · change (η r)⁻¹*(d j.val r).2 = (d j.val r).2 / η r
      exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  rw [eq]
  exact hA.prodMk hB

theorem cf31A5AllAerialFixedEllipsoidPath_continuous31
    (hAll : F.aerials = Finset.univ) (δ : ℝ) (hδ : 0 < δ)
    (gaps : ∀ r : ℝ, 0 < r → r < δ → cf31A5AllAerialCollarAdmissible31 F h x y r) :
    Continuous (cf31A5AllAerialFixedEllipsoidPath31 F h x y hAll δ hδ gaps :
      Set.Ico (0:ℝ) δ → CF31ARRTWEllipsoidProduct31 b m) := by
  apply continuous_pi
  intro S
  unfold cf31ARRTWEllipsoidTopology31
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro j
  change Continuous (fun r : Set.Ico (0:ℝ) δ =>
    (cf31A5AllAerialFixedEllipsoidPath31 F h x y hAll δ hδ gaps r S).val j)
  simp only [cf31A5AllAerialFixedEllipsoidPath_at31]
  by_cases hS : ∀ i ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F i
  · simp only [cf31A5AllAerialCollarFactorCoordinates31,dif_pos hS]
    exact continuous_const
  · simp only [cf31A5AllAerialCollarFactorCoordinates31,dif_neg hS]
    exact cf31A5AllAerialMixedIntervalCoord_continuous31 F h x y hAll S
      ((cf31A5AllAerialRetainedSubset_classify31 F h y hAll S).resolve_left hS) δ gaps j

#print axioms cf31A5AllAerialFixedEllipsoidPath_continuous31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
