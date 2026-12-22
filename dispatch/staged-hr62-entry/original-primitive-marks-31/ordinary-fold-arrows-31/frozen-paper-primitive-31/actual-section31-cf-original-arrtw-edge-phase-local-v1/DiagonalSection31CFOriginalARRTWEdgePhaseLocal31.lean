import HigherReconstruction.DiagonalSection31CFOriginalARRTWEdgePhase31

/-! Local angular forms on an already furnished ARRTW smooth chart.
Only the ordered direct and reflected pair coordinate evaluations
need smooth ambient extensions. The neighborhood on which the
pullback is compared is the actual open interior germ, not a boundary
point outside it. This does not produce a chart, a Stokes face, or a
boundary volume. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open Filter Topology
open scoped Classical
variable {b n : ℕ}

/-- Smooth raw evaluations of a site in the same two labelled ellipsoid
factors. The first/second place in each pair is kept throughout. -/
def cf31ARRTWA8PairFactor31 (p : CFDoubleOpenPair31 b n) (r : Bool)
    (w : (S : CF31ARRTWRetainedSubset31 b n) → CF31ARRTWEllipsoid (↥S.val)) : ℝ × ℝ :=
  if r then (w (cf31ARRTWPairSubset31 p)).val (cf31ARRTWPairSecond31 p)
  else (w (cf31ARRTWPairSubset31 p)).val (cf31ARRTWPairFirst31 p)

def cf31ARRTWA8PairAmbientDirection31
    (W : Bool → Chart ℝ b n → ℝ × ℝ)
    (y : Chart ℝ b n) : ℝ × ℝ :=
  let d := W false y - W true y
  (d.1 / Real.sqrt 2, d.2 / Real.sqrt 2)

theorem cf31ARRTWA8PairAmbientDirection_contDiffOn31
    (W : Bool → Chart ℝ b n → ℝ × ℝ) (N : Set (Chart ℝ b n))
    (hW : ∀ r, ContDiffOn ℝ 1 (W r) N) :
    ContDiffOn ℝ 1 (cf31ARRTWA8PairAmbientDirection31 W) N := by
  have d := (hW false).sub (hW true)
  exact (d.fst.div_const _).prodMk (d.snd.div_const _)

theorem cf31ARRTWA8PairAmbientDirection_openRead31 (p : CFDoubleOpenPair31 b n)
    (W : Bool → Chart ℝ b n → ℝ × ℝ) (y : Chart ℝ b n)
    (w : (S : CF31ARRTWRetainedSubset31 b n) → CF31ARRTWEllipsoid (↥S.val))
    (hW : ∀ r, W r y = cf31ARRTWA8PairFactor31 p r w) :
    cf31ARRTWA8PairAmbientDirection31 W y =
      cf31ARRTWPairDirection31 p (w (cf31ARRTWPairSubset31 p)) := by
  unfold cf31ARRTWA8PairAmbientDirection31
  rw [hW false,hW true]
  rfl

theorem cf31ARRTWEdgePhaseLocal_read31 (G : Graph b n) (e : Slot b n)
    (N : Set (Chart ℝ b n))
    (A C : Bool → Chart ℝ b n → ℝ × ℝ)
    (hA : ∀ r, ContDiffOn ℝ 1 (A r) N) (hC : ∀ r, ContDiffOn ℝ 1 (C r) N) :
    let p := cf31DoublePhaseDirectPair G e
    let q := cf31DoublePhaseReflectedPair G e
    let Θ : Chart ℝ b n → ℝ × ℝ := fun y =>
      cf31PhaseMul (cf31ARRTWA8PairAmbientDirection31 A y)
        (bar (cf31ARRTWA8PairAmbientDirection31 C y))
    ContDiffOn ℝ 1 Θ N ∧
      ∀ (U : CFConfPlus31 ℝ b n) (y : Chart ℝ b n),
      (∀ r, A r y = cf31ARRTWA8PairFactor31 p r (cf31ARRTWOpenEllipsoid31 U)) →
      (∀ r, C r y = cf31ARRTWA8PairFactor31 q r (cf31ARRTWOpenEllipsoid31 U)) →
      Θ y = cf31PrintedEdgePhase G (cfNormalizeAffine31 U).val e := by
  intro p q Θ
  constructor
  · have a := cf31ARRTWA8PairAmbientDirection_contDiffOn31 A N hA
    have c := cf31ARRTWA8PairAmbientDirection_contDiffOn31 C N hC
    exact ((a.fst.mul c.fst).sub (a.snd.mul c.snd.neg)).prodMk
      ((a.snd.mul c.fst).add (a.fst.mul c.snd.neg))
  · intro U y a c
    change cf31PhaseMul (cf31ARRTWA8PairAmbientDirection31 A y)
      (bar (cf31ARRTWA8PairAmbientDirection31 C y)) = _
    rw [cf31ARRTWA8PairAmbientDirection_openRead31 p A y (cf31ARRTWOpenEllipsoid31 U) a,
      cf31ARRTWA8PairAmbientDirection_openRead31 q C y (cf31ARRTWOpenEllipsoid31 U) c]
    exact cf31ARRTWEdgePhase_openChart31 G e U

#print axioms cf31ARRTWA8PairAmbientDirection_contDiffOn31
#print axioms cf31ARRTWA8PairAmbientDirection_openRead31
#print axioms cf31ARRTWEdgePhaseLocal_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
