import HROriginalKMTwoChartMap

/-! For a genuine pair of target open charts with a given actual pullback,
the local source inclusions glue in the reverse direction. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable {W L R X : Scheme.{u}} (f : W ⟶ L) (g : W ⟶ R)
  [IsOpenImmersion f] [IsOpenImmersion g] (j : L ⟶ X) (k : R ⟶ X)
  [IsOpenImmersion j] [IsOpenImmersion k]

def actualTwoOpenLeg : (b : Bool) → side L R b ⟶ X
  | false => j
  | true => k

instance actualTwoOpenLeg_open (b : Bool) : IsOpenImmersion (actualTwoOpenLeg j k b) := by
  cases b
  · exact inferInstanceAs (IsOpenImmersion j)
  · exact inferInstanceAs (IsOpenImmersion k)

variable (cov : ∀ x : X, ∃ (b : Bool) (y : side L R b), (actualTwoOpenLeg j k b).base y = x)

def actualTwoOpenCover : Scheme.OpenCover.{0} X :=
  Scheme.Cover.mkOfCovers Bool (side L R) (actualTwoOpenLeg j k) cov (actualTwoOpenLeg_open j k)

variable (h : IsPullback f g j k)

include h in
private theorem actualTwoOpenPair_compat (a b : Bool) :
    pullback.fst (actualTwoOpenLeg j k a) (actualTwoOpenLeg j k b) ≫ includeChart f g a =
      pullback.snd (actualTwoOpenLeg j k a) (actualTwoOpenLeg j k b) ≫ includeChart f g b := by
  cases a <;> cases b
  · change pullback.fst j j ≫ includeChart f g false = pullback.snd j j ≫ includeChart f g false
    rw [(cancel_mono j).mp (pullback.condition (f := j) (g := j))]
  · change pullback.fst j k ≫ includeChart f g false = pullback.snd j k ≫ includeChart f g true
    calc
      _ = h.isoPullback.inv ≫ (f ≫ includeChart f g false) := (h.isoPullback_inv_fst_assoc _).symm
      _ = h.isoPullback.inv ≫ (g ≫ includeChart f g true) :=
        congrArg (fun x => h.isoPullback.inv ≫ x)
          ((common_chart_agrees f g false).trans (common_chart_agrees f g true).symm)
      _ = _ := h.isoPullback_inv_snd_assoc _
  · change pullback.fst k j ≫ includeChart f g true = pullback.snd k j ≫ includeChart f g false
    calc
      _ = h.flip.isoPullback.inv ≫ (g ≫ includeChart f g true) := (h.flip.isoPullback_inv_fst_assoc _).symm
      _ = h.flip.isoPullback.inv ≫ (f ≫ includeChart f g false) :=
        congrArg (fun x => h.flip.isoPullback.inv ≫ x)
          ((common_chart_agrees f g true).trans (common_chart_agrees f g false).symm)
      _ = _ := h.flip.isoPullback_inv_snd_assoc _
  · change pullback.fst k k ≫ includeChart f g true = pullback.snd k k ≫ includeChart f g true
    rw [(cancel_mono k).mp (pullback.condition (f := k) (g := k))]

def actualTwoOpenIntoGluing : X ⟶ glued f g :=
  (actualTwoOpenCover j k cov).glueMorphisms (includeChart f g) (actualTwoOpenPair_compat f g j k h)

theorem actualTwoOpenIntoGluing_read (b : Bool) :
    actualTwoOpenLeg j k b ≫ actualTwoOpenIntoGluing f g j k cov h = includeChart f g b :=
  (actualTwoOpenCover j k cov).ι_glueMorphisms _ _ b

#print axioms actualTwoOpenIntoGluing_read
end AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
end
