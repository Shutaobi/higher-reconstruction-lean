import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientCoordinate31
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Genuine tangent columns of the original normalized S₂ collar.
The two point reads on the true ambient positive neighborhood give
Fréchet derivatives of that map; no filling-in of a Jacobian is used.
The retained derivatives are literal inner-coordinate projections.
The outside derivative sees only the physical inward scale. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)

def cf31A5ActualRetainedProjection31 (hAll : F.aerials = Finset.univ)
    (t : Slot b F.grounds.card) : CF31A5PositiveAmbient31 F →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R:=ℝ)
      (φ:=fun _ : Slot (F.aerials.card-1) F.grounds.card => ℝ)
        (cf31A5AllAerialAmbientSlot31 F hAll t)).comp
    (ContinuousLinearMap.fst ℝ (Chart ℝ (F.aerials.card-1) F.grounds.card) ℝ)

theorem cf31A5ActualPositiveAmbientPrinted_retained_hasFDerivAt31 (ha : 0 < F.aerials.card)
    (hAll : F.aerials = Finset.univ) (y : (cfRealNearOuter31 F h).X (K:=ℝ))
    (z : cf31A5PositiveAmbientBasic31 F)
    (hz : cf31A5ActualPositiveAdmissible31 F h (cf31A5PositiveAmbientInput31 F h ha y z))
    (t : Slot b F.grounds.card) :
    HasFDerivAt (fun p => cf31A5ActualPositiveAmbientPrinted31 F h ha y p
      (cf31A5AllAerialRetainedSlot31 F hAll t))
        (cf31A5ActualRetainedProjection31 F hAll t) z.val := by
  let P := cf31A5ActualRetainedProjection31 F hAll t
  have e : (fun p : CF31A5PositiveAmbient31 F =>
      cf31A5ActualPositiveAmbientPrinted31 F h ha y p (cf31A5AllAerialRetainedSlot31 F hAll t))
      =ᶠ[𝓝 z.val] (fun p => P p) := by
    filter_upwards [cf31A5PositiveAmbientAdmissible_eventually31 F h ha y z hz] with p hp
    obtain ⟨hd,hg⟩ := hp
    exact cf31A5ActualPositiveAmbientPrinted_retained31 F h ha hAll y ⟨p,hd⟩ hg t
  exact e.hasFDerivAt_iff.mpr P.hasFDerivAt

def cf31A5ActualOutsideNormalProjection31 (ρ : ℝ) : CF31A5PositiveAmbient31 F →L[ℝ] ℝ :=
  ((1 : ℝ →L[ℝ] ℝ).smulRight ((-((-1 : ℝ)^F.before)) / (ρ^2))).comp
    (ContinuousLinearMap.snd ℝ (Chart ℝ (F.aerials.card-1) F.grounds.card) ℝ)

theorem cf31A5ActualPositiveAmbientPrinted_outside_hasFDerivAt31 (ha : 0 < F.aerials.card)
    (hAll : F.aerials = Finset.univ) (y : (cfRealNearOuter31 F h).X (K:=ℝ))
    (z : cf31A5PositiveAmbientBasic31 F)
    (hz : cf31A5ActualPositiveAdmissible31 F h (cf31A5PositiveAmbientInput31 F h ha y z))
    (j : {j : Fin m // j ∉ F.grounds}) :
    HasFDerivAt (fun p => cf31A5ActualPositiveAmbientPrinted31 F h ha y p (.inr j.val))
      (cf31A5ActualOutsideNormalProjection31 F z.val.2) z.val := by
  let ε : ℝ := (-1 : ℝ)^F.before
  let ρ := z.val.2
  have hρ : 0 < ρ := z.property.2
  have e : (fun p : CF31A5PositiveAmbient31 F =>
      cf31A5ActualPositiveAmbientPrinted31 F h ha y p (.inr j.val))
      =ᶠ[𝓝 z.val] (fun p => ε / p.2) := by
    filter_upwards [cf31A5PositiveAmbientAdmissible_eventually31 F h ha y z hz] with p hp
    obtain ⟨hd,hg⟩ := hp
    exact cf31A5ActualPositiveAmbientPrinted_outside31 F h ha hAll y ⟨p,hd⟩ hg j
  have d : HasDerivAt (fun t : ℝ => ε/t) (-ε/(ρ^2)) ρ := by
    have d' : HasDerivAt (fun t : ℝ => ε/t) (-(ε/(ρ^2))) ρ := by
      simpa only [div_eq_mul_inv,mul_neg] using
        (hasDerivAt_inv hρ.ne').const_mul ε
    simpa only [neg_div] using d'
  have hd : HasFDerivAt (fun p : CF31A5PositiveAmbient31 F => ε/p.2)
      (cf31A5ActualOutsideNormalProjection31 F ρ) z.val := by
    have hs : HasFDerivAt (fun p : CF31A5PositiveAmbient31 F => p.2)
        (ContinuousLinearMap.snd ℝ (Chart ℝ (F.aerials.card-1) F.grounds.card) ℝ) z.val :=
      hasFDerivAt_snd
    exact d.hasFDerivAt.comp z.val hs
  exact e.hasFDerivAt_iff.mpr hd

#print axioms cf31A5ActualPositiveAmbientPrinted_retained_hasFDerivAt31
#print axioms cf31A5ActualPositiveAmbientPrinted_outside_hasFDerivAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
