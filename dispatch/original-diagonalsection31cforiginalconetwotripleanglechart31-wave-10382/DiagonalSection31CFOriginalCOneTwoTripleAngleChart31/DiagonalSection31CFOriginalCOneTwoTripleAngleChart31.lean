import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleCollarChart31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoHalfEllipse31
import Mathlib.Topology.Homeomorph.Lemmas

/-! Install the actual same compact-chamber triple chart in the domain
of inward radius and interval angle, a relative open subset of the
two-factor corner model. This is not a declaration of smoothness of
all transitions in the original compactification. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoAngleModelSector31 : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ z.2 ∈ cf31COneTwoAngleInterval31}

def cf31COneTwoAngleIntoParameters31 (z : ℝ × ℝ) : CF31COneTwoCollarParameters31 :=
  (z.1,cf31COneTwoAngleEllipse31 z.2)

def cf31COneTwoAngleChartTarget31 (j : Fin 2) : Set (ℝ × ℝ) :=
  cf31COneTwoAngleModelSector31 ∩
    cf31COneTwoAngleIntoParameters31 ⁻¹' cf31COneTwoCollarParameterOpen31 j

theorem cf31COneTwoAngleIntoParameters_continuous31 :
    Continuous cf31COneTwoAngleIntoParameters31 := by
  have h : Continuous cf31COneTwoAngleEllipse31 :=
    (continuous_const.mul Real.continuous_cos).prodMk (continuous_const.mul Real.continuous_sin)
  exact continuous_fst.prodMk (h.comp continuous_snd)

theorem cf31COneTwoAngleChartTarget_relativeOpen31 (j : Fin 2) :
    IsOpen ((Subtype.val : cf31COneTwoAngleModelSector31 → ℝ × ℝ) ⁻¹'
      cf31COneTwoAngleChartTarget31 j) := by
  have hEq : (Subtype.val : cf31COneTwoAngleModelSector31 → ℝ × ℝ) ⁻¹'
      cf31COneTwoAngleChartTarget31 j =
      (cf31COneTwoAngleIntoParameters31 ∘ Subtype.val) ⁻¹' cf31COneTwoCollarParameterOpen31 j := by
    ext z
    exact ⟨fun e => e.2,fun e => ⟨z.property,e⟩⟩
  rw [hEq]
  exact (cf31COneTwoCollarParameterOpen_isOpen31 j).preimage
    (cf31COneTwoAngleIntoParameters_continuous31.comp continuous_subtype_val)

private def cf31COneTwoAngleChartForget31 (p : CF31COneTwoCollarParameters31) : ℝ × ℝ :=
  (p.1,cf31COneTwoEllipseAngle31 p.2)

private theorem cf31COneTwoAngleChartForget_read31 (p : CF31COneTwoCollarParameters31)
    (hp : p ∈ cf31COneTwoCollarQuadrant31) :
    cf31COneTwoAngleIntoParameters31 (cf31COneTwoAngleChartForget31 p) = p :=
  Prod.ext rfl (cf31COneTwoEllipseAngle_right31 p.2 ⟨hp.2.1,hp.2.2⟩)

def cf31COneTwoAngleParameterHomeomorph31 (j : Fin 2) :
    (cf31COneTwoAngleChartTarget31 j) ≃ₜ (cf31COneTwoTripleChartTarget31 j) where
  toFun z := by
    have h := cf31COneTwoAngleEllipse_mem31 z.val.2 z.property.1.2
    exact ⟨cf31COneTwoAngleIntoParameters31 z.val,⟨⟨z.property.1.1,h.1,h.2⟩,z.property.2⟩⟩
  invFun p := by
    have h := cf31COneTwoAngleChartForget_read31 p.val p.property.1
    refine ⟨cf31COneTwoAngleChartForget31 p.val,⟨⟨p.property.1.1,
      cf31COneTwoEllipseAngle_mem31 p.val.2⟩,?_⟩⟩
    change cf31COneTwoAngleIntoParameters31 (cf31COneTwoAngleChartForget31 p.val) ∈
      cf31COneTwoCollarParameterOpen31 j
    rw [h]
    exact p.property.2
  left_inv z :=
    Subtype.ext (Prod.ext rfl (cf31COneTwoEllipseAngle_left31 z.val.2 z.property.1.2))
  right_inv p := Subtype.ext (cf31COneTwoAngleChartForget_read31 p.val p.property.1)
  continuous_toFun := (cf31COneTwoAngleIntoParameters_continuous31.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have h : Continuous cf31COneTwoEllipseAngle31 :=
      Real.continuous_arccos.comp (continuous_fst.div_const (Real.sqrt (3/2:ℝ)))
    have h' : Continuous cf31COneTwoAngleChartForget31 := continuous_fst.prodMk (h.comp continuous_snd)
    exact (h'.comp continuous_subtype_val).subtype_mk _

def cf31COneTwoOriginalAngleChart31 (j : Fin 2) :
    (cf31COneTwoTripleChartSource31 j) ≃ₜ (cf31COneTwoAngleChartTarget31 j) :=
  (cf31COneTwoTripleChart_homeomorph31 j).trans (cf31COneTwoAngleParameterHomeomorph31 j).symm

theorem cf31COneTwoOriginalAngleChart_ambientRead31 (j : Fin 2)
    (p : cf31COneTwoAngleChartTarget31 j) :
    cf31COneTwoNativeCollarRead31 j ((cf31COneTwoOriginalAngleChart31 j).symm p).val =
      cf31COneTwoCollarValue31 j (cf31COneTwoAngleIntoParameters31 p.val) :=
  cf31COneTwoTripleChart_homeomorph_rightRead31 j (cf31COneTwoAngleParameterHomeomorph31 j p)

#print axioms cf31COneTwoAngleChartTarget_relativeOpen31
#print axioms cf31COneTwoAngleParameterHomeomorph31
#print axioms cf31COneTwoOriginalAngleChart31
#print axioms cf31COneTwoOriginalAngleChart_ambientRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
