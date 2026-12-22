import HROriginalKMOpenIntersection
import Mathlib.AlgebraicGeometry.Gluing

/-!
# Two given open charts glued along one actual common open

The object is the native scheme colimit of the wide span. Its two images
cover it, and the intersection is the given same common open, as schemes.
For the first KM graph this is to be instantiated with the u/v wire cuts
and their original reciprocal common open, not with arbitrary isomorphic
charts divorced from their ring arrows.
-/

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue

universe u

noncomputable section

variable {W L R : Scheme.{u}} (f : W ⟶ L) (g : W ⟶ R)

def side (L R : Scheme.{u}) : Bool → Scheme.{u}
  | false => L
  | true => R

def leg : (b : Bool) → W ⟶ side L R b
  | false => f
  | true => g

abbrev diagram : WidePushoutShape Bool ⥤ Scheme.{u} :=
  WidePushoutShape.wideSpan W (side L R) (leg f g)

variable [IsOpenImmersion f] [IsOpenImmersion g]

instance diagram_map_open {i j : WidePushoutShape Bool} (a : i ⟶ j) :
    IsOpenImmersion ((diagram f g).map a) := by
  obtain i | b := a
  · rw [WidePushoutShape.hom_id, CategoryTheory.Functor.map_id]
    infer_instance
  · cases b
    · exact ‹IsOpenImmersion f›
    · exact ‹IsOpenImmersion g›

abbrev glued : Scheme.{u} := colimit (diagram f g)

def includeChart (b : Bool) : side L R b ⟶ glued f g :=
  colimit.ι (diagram f g) (some b)

def head : W ⟶ glued f g := colimit.ι (diagram f g) none

theorem includeChart_open (b : Bool) : IsOpenImmersion (includeChart f g b) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (diagram f g) (some b)))

theorem common_chart_agrees (b : Bool) : leg f g b ≫ includeChart f g b = head f g :=
  colimit.w (diagram f g) (WidePushoutShape.Hom.init b)

private theorem common_chart_read (b : Bool) (w : W) :
    (includeChart f g b).base ((leg f g b).base w) = (head f g).base w := by
  rw [← Scheme.comp_base_apply, common_chart_agrees]

theorem charts_cover (x : glued f g) : ∃ b y, (includeChart f g b).base y = x := by
  let 𝒰 := Scheme.IsLocallyDirected.openCover (diagram f g)
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq x
  change (colimit.ι (diagram f g) i).base y = x at hy
  cases i with
  | none =>
    exact ⟨false, (leg f g false).base y, (common_chart_read f g false y).trans hy⟩
  | some b =>
    exact ⟨b, y, hy⟩

theorem actual_intersection_range :
    Set.range (head f g).base =
      Set.range (includeChart f g false).base ∩ Set.range (includeChart f g true).base := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨⟨_, common_chart_read f g false w⟩, ⟨_, common_chart_read f g true w⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have h := ha.trans hb.symm
    obtain ⟨i, l, r, w, hw, _⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (F := diagram f g)).mp h
    cases i with
    | none =>
      cases l
      cases r
      refine ⟨w, (common_chart_read f g false w).symm.trans ?_⟩
      change (leg f g false).base w = a at hw
      rw [hw]
      exact ha
    | some i =>
      cases l
      cases r

/-- This is the given common open, not just any schemes with the same
underlying intersection as sets. -/
theorem exact_intersection :
    IsPullback f g (includeChart f g false) (includeChart f g true) := by
  letI := includeChart_open f g false
  letI := includeChart_open f g true
  have hL : f ≫ includeChart f g false = head f g := common_chart_agrees f g false
  have hR : g ≫ includeChart f g true = head f g := common_chart_agrees f g true
  refine Scheme.HROriginalKMOpenIntersection.isPullback_of_actual_range
    f g (includeChart f g false) (includeChart f g true) (hL.trans hR.symm) ?_
  apply TopologicalSpace.Opens.ext
  change Set.range (f ≫ includeChart f g false).base =
    Set.range (includeChart f g false).base ∩ Set.range (includeChart f g true).base
  rw [hL]
  exact actual_intersection_range f g

end

end AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue

open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue

#print axioms includeChart_open
#print axioms common_chart_agrees
#print axioms charts_cover
#print axioms actual_intersection_range
#print axioms exact_intersection
