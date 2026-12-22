import HROriginalKMMarkedP1StandardBaseMap
import HROriginalKMMarkedP1ChartRange

/-! The actual standard line over the new base is itself the pullback.
The inverse image of each of the two named charts is computed through
its true principal overlap, and then the ordinary affine base changes
give the genuine global universal property. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMMarkedAffineProduct HROriginalKMPrincipalRingScheme
open AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange
universe u
variable {R B : Type u} [CommRing R] [CommRing B] (s : R →+* B)

attribute [local instance] lineInclude_isOpen

theorem lineStandardBaseChange_chart_range (a : Bool) :
    Set.range (lineInclude B a).base =
      (lineStandardBaseChangeMap s).base ⁻¹' Set.range (lineInclude R a).base := by
  ext x
  obtain ⟨b, y, rfl⟩ := lineChart_cover B x
  change (lineInclude B b).base y ∈ Set.range (lineInclude B a).base ↔
    (lineStandardBaseChangeMap s).base ((lineInclude B b).base y) ∈ Set.range (lineInclude R a).base
  rw [← Scheme.comp_base_apply, lineStandardBaseChangeMap_chart, Scheme.comp_base_apply]
  by_cases hab : a = b
  · subst a
    exact ⟨fun _ => ⟨(lineStdAffineMap s).base y, rfl⟩, fun _ => ⟨y, rfl⟩⟩
  · have ha : a = !b := by cases a <;> cases b <;> simp_all
    rw [ha, lineInclude_other_preimage, lineInclude_other_preimage]
    change lineX B ∉ (y : PrimeSpectrum (LineAffineRing B)).asIdeal ↔
      lineAffineBaseMap s (lineX R) ∉ (y : PrimeSpectrum (LineAffineRing B)).asIdeal
    rw [lineAffineBaseMap_x]

theorem lineStandardBaseChange_chart_isPullback (a : Bool) :
    IsPullback (lineInclude B a) (lineStdAffineMap s) (lineStandardBaseChangeMap s) (lineInclude R a) :=
  nativePullback_from_preimage (lineStandardBaseChangeMap_chart s a) (lineStandardBaseChange_chart_range s a)

def lineStandardBaseChangeData :
    HROriginalKMBaseChangeOpenDescent.Data (markedP1StdCover R) (lineToBase R) (exactSpecMap s)
      (lineStandardBaseChangeMap s) (lineToBase B) where
  square := lineStandardBaseChangeMap_toBase s
  chart := fun _ => lineAffine B
  inc := lineInclude B
  toOld := fun _ => lineStdAffineMap s
  restricted := lineStandardBaseChange_chart_isPullback s
  localPB := by
    intro a
    change IsPullback (lineStdAffineMap s) (lineInclude B a ≫ lineToBase B)
      (lineInclude R a ≫ lineToBase R) (exactSpecMap s)
    rw [lineInclude_toBase, lineInclude_toBase]
    exact freePolynomial_baseChange_isPullback Unit s

theorem lineStandardBaseChange_isPullback :
    IsPullback (lineStandardBaseChangeMap s) (lineToBase B) (lineToBase R) (exactSpecMap s) :=
  HROriginalKMBaseChangeOpenDescent.global_isPullback (lineStandardBaseChangeData s)

#print axioms lineStandardBaseChange_chart_range
#print axioms lineStandardBaseChange_chart_isPullback
#print axioms lineStandardBaseChange_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
