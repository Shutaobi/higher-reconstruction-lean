import HROriginalKMMarkedP1TestMap

/-! The inverse image of the opposite standard projective-line chart is
exactly the distinguished open on the actual one-variable affine chart.
This is computed in the native gluing, not by assuming coverage of a
different projective space. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMPrincipalRingScheme
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (R : Type u) [CommRing R]

def lineCommonLeg : Bool → (lineCommon R ⟶ lineAffine R)
  | false => lineLeft R
  | true => lineRight R

theorem lineCommonLeg_glued (b : Bool) :
    lineCommonLeg R b ≫ lineInclude R b = head (lineLeft R) (lineRight R) := by
  cases b
  · exact common_chart_agrees _ _ false
  · exact common_chart_agrees _ _ true

theorem lineCommonLeg_range (b : Bool) :
    Set.range (lineCommonLeg R b).base =
      ((PrimeSpectrum.basicOpen (lineX R)) : Set (PrimeSpectrum (LineAffineRing R))) := by
  cases b
  · exact exactPrincipalSpec_range (lineX R)
  · exact exactSpec_principalRange (lineOtherRead R) (lineX R) (lineCommonFlipEquiv R)
      (lineCommonFlipEquiv_comp R)

private theorem lineCommon_image (b : Bool) :
    Set.range (head (lineLeft R) (lineRight R)).base =
      Set.range (lineInclude R b).base ∩ Set.range (lineInclude R (!b)).base := by
  cases b
  · exact actual_intersection_range (lineLeft R) (lineRight R)
  · exact (actual_intersection_range (lineLeft R) (lineRight R)).trans (Set.inter_comm _ _)

private theorem lineCommonLeg_point (b : Bool) (w : lineCommon R) :
    (lineInclude R b).base ((lineCommonLeg R b).base w) =
      (head (lineLeft R) (lineRight R)).base w := by
  rw [← Scheme.comp_base_apply, lineCommonLeg_glued]

theorem lineInclude_other_preimage (b : Bool) (x : lineAffine R) :
    (lineInclude R b).base x ∈ Set.range (lineInclude R (!b)).base ↔
      x ∈ PrimeSpectrum.basicOpen (lineX R) := by
  have hh := lineCommon_image R b
  letI := lineInclude_isOpen R b
  have hr : x ∈ Set.range (lineCommonLeg R b).base ↔ x ∈ PrimeSpectrum.basicOpen (lineX R) :=
    Iff.of_eq (congrArg (fun U : Set (PrimeSpectrum (LineAffineRing R)) =>
      (x : PrimeSpectrum (LineAffineRing R)) ∈ U) (lineCommonLeg_range R b))
  constructor
  · intro hx
    have hpair : (lineInclude R b).base x ∈
        Set.range (lineInclude R b).base ∩ Set.range (lineInclude R (!b)).base :=
      ⟨⟨x, rfl⟩, hx⟩
    rw [← hh] at hpair
    obtain ⟨w, hw⟩ := hpair
    exact hr.mp ⟨w, (lineInclude R b).isOpenEmbedding.injective ((lineCommonLeg_point R b w).trans hw)⟩
  · intro hx
    obtain ⟨w, rfl⟩ := hr.mpr hx
    exact ⟨(lineCommonLeg R (!b)).base w,
      (lineCommonLeg_point R (!b) w).trans (lineCommonLeg_point R b w).symm⟩

variable {R} {S : Type u} [CommRing S]

theorem lineTestChart_in_chart (read : R →+* S) (x : S) (a b : Bool)
    (p : Spec (CommRingCat.of S)) :
    (lineInclude R a).base ((lineTestChart read x).base p) ∈ Set.range (lineInclude R b).base ↔
      a = b ∨ p ∈ PrimeSpectrum.basicOpen x := by
  by_cases h : a = b
  · subst b
    exact ⟨fun _ => Or.inl rfl, fun _ => ⟨(lineTestChart read x).base p, rfl⟩⟩
  · have hb : b = !a := by cases a <;> cases b <;> simp_all
    rw [or_iff_right h, hb, lineInclude_other_preimage]
    change lineRead read x (lineX R) ∉ (p : PrimeSpectrum S).asIdeal ↔ x ∉ (p : PrimeSpectrum S).asIdeal
    rw [lineRead_x]

#print axioms lineCommonLeg_range
#print axioms lineInclude_other_preimage
#print axioms lineTestChart_in_chart

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
