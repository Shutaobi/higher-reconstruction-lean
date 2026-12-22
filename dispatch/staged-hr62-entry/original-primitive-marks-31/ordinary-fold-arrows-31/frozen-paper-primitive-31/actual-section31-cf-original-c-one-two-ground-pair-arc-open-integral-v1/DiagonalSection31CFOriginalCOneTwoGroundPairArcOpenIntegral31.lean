import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundCollarChiJacobian31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundPairLabelledOutwardRow31
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The actual original outward ground-pair Codim one-form integrates
to its native ordered one-edge factor on the open face. Separating the
open θ-chart from compact boundary integration keeps both the normal
orientation and the measure on their real domains. This is one row of
the six-face labelling, not global Stokes or an endpoint statement. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open FaceCensus MeasureTheory
attribute [local instance] cf31OriginalFactorMeasurableSpace31

/-- The open-face scalar coefficient is evaluated on the actual
retained pair directions of this specific Codim arc. Its extension
by zero only fixes a representative for the restricted angle measure. -/
def cf31COneTwoGroundPairArcOpenDensity31
    {G : Codim 0 2} (e : ↥G.arcs) (θ : ℝ) : ℝ := by
  classical
  exact if h : θ ∈ Set.Ioo (0:ℝ) Real.pi then
    let w := cf31COneTwoGroundCollarAnglePoint31 0 θ le_rfl
      (by norm_num : (0:ℝ) < 1/3) ⟨h.1.le,h.2.le⟩
    cf31CircleForm (cf31ARRTWOriginalCodimPhase31 e w.val)
      (deriv (fun u => (cf31COneTwoGroundAnglePhase31 u).1) θ,
       deriv (fun u => (cf31COneTwoGroundAnglePhase31 u).2) θ) / (2*Real.pi)
  else 0

theorem cf31COneTwoGroundPairArcOpenDensity_read31
    {G : Codim 0 2} (e : ↥G.arcs) (j : Fin 2) (he : e.val.2 = .inr j)
    (θ : ℝ) (hθ : θ ∈ Set.Ioo (0:ℝ) Real.pi) :
    cf31COneTwoGroundPairArcOpenDensity31 e θ =
      cf31COneTwoGroundCollarAngularDensity31 θ := by
  classical
  unfold cf31COneTwoGroundPairArcOpenDensity31
  rw [dif_pos hθ]
  have h := (cf31COneTwoGroundPairLabelledOutwardRow31 e j he θ hθ.1 hθ.2).2.2
  refine h.trans ?_
  let χ := cf31COneTwoGroundCollarChi31 θ
  exact congrArg (fun a : ℝ => cf31COneTwoGroundCollarRate31 θ * a)
    (show cf31COneTwoOneEdgeNormalized31 (cf31COneTwoFactorChart31 χ) =
        cf31COneTwoGroundCollarReferenceDensity31 χ from
      congrArg (fun r : ℝ => r/(2*Real.pi))
        (cf31COneTwoOneEdgeFactor_density31 (cf31COneTwoFactorChart31 χ)))

theorem cf31COneTwoGroundPairArcOpenDensity_integrable31 {G : Codim 0 2} (e : ↥G.arcs) :
    IntegrableOn (cf31COneTwoGroundPairArcOpenDensity31 e) (Set.Ioo (0:ℝ) Real.pi) := by
  cases he : e.val.2 with
  | inl i =>
    have hs : i = e.val.1 := Fin.ext (by omega)
    exact False.elim ((G.proper e.val e.property) (he.trans (congrArg Sum.inl hs)))
  | inr j =>
    refine cf31COneTwoGroundCollarAngularDensity_integrable31.congr_fun ?_ measurableSet_Ioo
    intro θ hθ
    exact (cf31COneTwoGroundPairArcOpenDensity_read31 e j he θ hθ).symm

/-- This is positive in the original outward-first chart, as checked
pointwise by the consumed row lemma. No second 2π and no second
boundary sign is inserted into the original factor measure. -/
theorem cf31COneTwoGroundPairArcOpenIntegral31 {G : Codim 0 2} (e : ↥G.arcs) :
    (∫ θ in Set.Ioo (0:ℝ) Real.pi, cf31COneTwoGroundPairArcOpenDensity31 e θ) =
      ∫ x, cf31COneTwoOneEdgeNormalized31 x
        ∂(cf31OriginalFactorVolume31 cf31COneTwoOneEdgeFactor31) := by
  cases he : e.val.2 with
  | inl i =>
    have hs : i = e.val.1 := Fin.ext (by omega)
    exact False.elim ((G.proper e.val e.property) (he.trans (congrArg Sum.inl hs)))
  | inr j =>
    calc
      _ = ∫ θ in Set.Ioo (0:ℝ) Real.pi, cf31COneTwoGroundCollarAngularDensity31 θ :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
          (fun θ hθ => cf31COneTwoGroundPairArcOpenDensity_read31 e j he θ hθ)
      _ = _ := cf31COneTwoGroundCollarAngularDensity_integral31

#print axioms cf31COneTwoGroundPairArcOpenDensity_read31
#print axioms cf31COneTwoGroundPairArcOpenDensity_integrable31
#print axioms cf31COneTwoGroundPairArcOpenIntegral31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
end
