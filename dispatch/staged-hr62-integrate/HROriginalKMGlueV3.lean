import Mathlib.AlgebraicGeometry.Gluing

/-!
# Original KM graph descent in Schemes

The checked charts and their true transition maps give D. The morphisms j must land
in a single scheme X (ultimately the original universal iterated KM graph). The
pair test is that this same overlap is the scheme-theoretic intersection in X,
not merely that the two ordinary functions agree on points. No global comparison
is an input. This module does not assert the original graph has that cover.
-/

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.HROriginalKMGlue

universe u

noncomputable section

variable (D : Scheme.GlueData.{u}) {X : Scheme.{u}}
variable (j : (i : D.J) → D.U i ⟶ X)

def targetCover
    (hOpen : ∀ i, IsOpenImmersion (j i))
    (hCover : ∀ x : X, ∃ i y, (j i).base y = x) : OpenCover.{u} X :=
  Cover.mkOfCovers D.J D.U j hCover hOpen

variable
  (hPair : ∀ i k, D.f i k ≫ j i = (D.t i k ≫ D.f k i) ≫ j k)

def toTarget : D.glued ⟶ X := by
  fapply Multicoequalizer.desc
  · exact j
  · rintro ⟨i, k⟩
    exact hPair i k

theorem toTarget_on_chart (i : D.J) : D.ι i ≫ toTarget D j hPair = j i :=
  Multicoequalizer.π_desc _ _ _ _ _

variable [hOpen : ∀ i, IsOpenImmersion (j i)]

variable
  (hPullback : ∀ i k, IsLimit
    (PullbackCone.mk (D.f i k) (D.t i k ≫ D.f k i) (hPair i k)))

include hPullback in
theorem inverse_chart_compatible (i k : D.J) :
    pullback.fst (j i) (j k) ≫ D.ι i =
      pullback.snd (j i) (j k) ≫ D.ι k := by
  let P := PullbackCone.mk (pullback.fst (j i) (j k)) (pullback.snd (j i) (j k))
    pullback.condition
  let g : pullback (j i) (j k) ⟶ D.V (i, k) := (hPullback i k).lift P
  have hg₁ : g ≫ D.f i k = pullback.fst (j i) (j k) :=
    (hPullback i k).fac P WalkingCospan.left
  have hg₂ : g ≫ (D.t i k ≫ D.f k i) = pullback.snd (j i) (j k) :=
    (hPullback i k).fac P WalkingCospan.right
  rw [← hg₁, ← hg₂]
  simp only [Category.assoc, D.glue_condition]

variable (hCover : ∀ x : X, ∃ i y, (j i).base y = x)

def fromTarget : X ⟶ D.glued :=
  (targetCover D j hOpen hCover).glueMorphisms D.ι
    (inverse_chart_compatible D j hPair hPullback)

theorem fromTarget_on_chart (i : D.J) :
    j i ≫ fromTarget D j hPair hPullback hCover = D.ι i :=
  (targetCover D j hOpen hCover).ι_glueMorphisms D.ι
    (inverse_chart_compatible D j hPair hPullback) i

/-- A gluing of the actual chart diagram recovers the common scheme on which it
is a jointly covering family with those same scheme-theoretic intersections. -/
def comparison : D.glued ≅ X where
  hom := toTarget D j hPair
  inv := fromTarget D j hPair hPullback hCover
  hom_inv_id := by
    apply D.openCover.hom_ext
    intro i
    change D.ι i ≫ (toTarget D j hPair ≫ fromTarget D j hPair hPullback hCover) =
      D.ι i ≫ 𝟙 _
    rw [← Category.assoc, toTarget_on_chart, fromTarget_on_chart, Category.comp_id]
  inv_hom_id := by
    apply (targetCover D j hOpen hCover).hom_ext
    intro i
    change j i ≫ (fromTarget D j hPair hPullback hCover ≫ toTarget D j hPair) =
      j i ≫ 𝟙 _
    rw [← Category.assoc, fromTarget_on_chart, toTarget_on_chart, Category.comp_id]

theorem comparison_on_chart (i : D.J) :
    D.ι i ≫ (comparison D j hPair hPullback hCover).hom = j i :=
  toTarget_on_chart D j hPair i

theorem comparison_inv_on_chart (i : D.J) :
    j i ≫ (comparison D j hPair hPullback hCover).inv = D.ι i :=
  fromTarget_on_chart D j hPair hPullback hCover i

theorem comparison_on_overlap (i k : D.J) :
    D.f i k ≫ D.ι i ≫ (comparison D j hPair hPullback hCover).hom =
      (D.t i k ≫ D.f k i) ≫ j k := by
  rw [comparison_on_chart D j hPair hPullback hCover, hPair i k]

/-- If both structural maps to the specified base have the same chart readings,
then the comparison is over that base (an identity of scheme morphisms). -/
theorem comparison_over {S : Scheme.{u}} (p : X ⟶ S) (q : D.glued ⟶ S)
    (hBase : ∀ i, j i ≫ p = D.ι i ≫ q) :
    (comparison D j hPair hPullback hCover).hom ≫ p = q := by
  apply D.openCover.hom_ext
  intro i
  change D.ι i ≫ ((comparison D j hPair hPullback hCover).hom ≫ p) = D.ι i ≫ q
  rw [← Category.assoc, comparison_on_chart D j hPair hPullback hCover]
  exact hBase i

end

end AlgebraicGeometry.Scheme.HROriginalKMGlue

#print axioms AlgebraicGeometry.Scheme.HROriginalKMGlue.toTarget_on_chart
#print axioms AlgebraicGeometry.Scheme.HROriginalKMGlue.inverse_chart_compatible
#print axioms AlgebraicGeometry.Scheme.HROriginalKMGlue.comparison
#print axioms AlgebraicGeometry.Scheme.HROriginalKMGlue.comparison_on_chart
#print axioms AlgebraicGeometry.Scheme.HROriginalKMGlue.comparison_inv_on_chart
#print axioms AlgebraicGeometry.Scheme.HROriginalKMGlue.comparison_on_overlap
#print axioms AlgebraicGeometry.Scheme.HROriginalKMGlue.comparison_over
