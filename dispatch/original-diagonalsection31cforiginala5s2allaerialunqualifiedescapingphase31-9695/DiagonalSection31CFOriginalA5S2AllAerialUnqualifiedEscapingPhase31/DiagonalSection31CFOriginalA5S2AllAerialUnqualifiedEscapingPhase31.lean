import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedRawSmooth31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedMixedPair31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCodimPhase31
import Mathlib.Tactic.Ring

/-! Nonvacuous escaping phase for any old codimension arc from
the collapsing all-aerial real cluster to the actual old outside
ground. This is the same two-pair harmonic formula evaluated on
the original graph-independent raw points. The angle extension
uses the ordinary nonzero gap neighborhood, not Clean. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

def cf31A5OriginalUnqualifiedPairGap31 (p : CFDoubleOpenPair31 b m)
    (z : CF31A5PositiveAmbient31 F) : ℝ × ℝ :=
  cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z p.val.1 -
    cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z p.val.2

def cf31A5OriginalUnqualifiedEscapingPhase31 (e : ↥G.arcs)
    (z : CF31A5PositiveAmbient31 F) : ℝ × ℝ :=
  cf31PhaseMul (cf31UnitPhase
    (cf31A5OriginalUnqualifiedPairGap31 F ha hAll (cf31A5CodimDirectPair31 e) z))
      (bar (cf31UnitPhase
        (cf31A5OriginalUnqualifiedPairGap31 F ha hAll (cf31A5CodimReflectedPair31 e) z)))

def cf31A5OriginalUnqualifiedPairOpen31 (e : ↥G.arcs) : Set (CF31A5PositiveAmbient31 F) :=
  {z | 0 < radius (cf31A5OriginalUnqualifiedPairGap31 F ha hAll (cf31A5CodimDirectPair31 e) z) ∧
    0 < radius (cf31A5OriginalUnqualifiedPairGap31 F ha hAll (cf31A5CodimReflectedPair31 e) z)}

private theorem cf31A5OriginalUnqualifiedPairGap_contDiff31 {k : WithTop ℕ∞}
    (p : CFDoubleOpenPair31 b m) :
    ContDiff ℝ k (cf31A5OriginalUnqualifiedPairGap31 F ha hAll p) :=
  (cf31A5OriginalUnqualifiedRawDoubled_contDiff31 F ha hAll p.val.1).sub
    (cf31A5OriginalUnqualifiedRawDoubled_contDiff31 F ha hAll p.val.2)

private theorem cf31A5OriginalUnqualifiedPairGapRadius_contDiff31 {k : WithTop ℕ∞}
    (p : CFDoubleOpenPair31 b m) :
    ContDiff ℝ k (fun z => radius (cf31A5OriginalUnqualifiedPairGap31 F ha hAll p z)) := by
  have D := cf31A5OriginalUnqualifiedPairGap_contDiff31 (k:=k) F ha hAll p
  exact (D.fst.mul D.fst).add (D.snd.mul D.snd)

theorem cf31A5OriginalUnqualifiedPairOpen_isOpen31 (e : ↥G.arcs) :
    IsOpen (cf31A5OriginalUnqualifiedPairOpen31 F ha hAll e) :=
  (isOpen_Ioi.preimage
    (cf31A5OriginalUnqualifiedPairGapRadius_contDiff31 (k:=1) F ha hAll
      (cf31A5CodimDirectPair31 e)).continuous).inter
    (isOpen_Ioi.preimage
      (cf31A5OriginalUnqualifiedPairGapRadius_contDiff31 (k:=1) F ha hAll
        (cf31A5CodimReflectedPair31 e)).continuous)

theorem cf31A5OriginalUnqualifiedEscapingPhase_contDiffOn31 {k : WithTop ℕ∞} (e : ↥G.arcs) :
    ContDiffOn ℝ k (cf31A5OriginalUnqualifiedEscapingPhase31 F ha hAll e)
      (cf31A5OriginalUnqualifiedPairOpen31 F ha hAll e) := by
  let O := cf31A5OriginalUnqualifiedPairOpen31 F ha hAll e
  let d := cf31A5CodimDirectPair31 e
  let r := cf31A5CodimReflectedPair31 e
  have u (p : CFDoubleOpenPair31 b m)
      (hp : ∀ z ∈ O, 0 < radius (cf31A5OriginalUnqualifiedPairGap31 F ha hAll p z)) :
      ContDiffOn ℝ k (fun z => cf31UnitPhase (cf31A5OriginalUnqualifiedPairGap31 F ha hAll p z)) O := by
    have g := cf31A5OriginalUnqualifiedPairGap_contDiff31 (k:=k) F ha hAll p
    have v := cf31A5OriginalUnqualifiedPairGapRadius_contDiff31 (k:=k) F ha hAll p
    have hs := v.contDiffOn.sqrt (fun z hz => (hp z hz).ne')
    have hn (z : CF31A5PositiveAmbient31 F) (hz : z ∈ O) :
        Real.sqrt (radius (cf31A5OriginalUnqualifiedPairGap31 F ha hAll p z)) ≠ 0 :=
      (Real.sqrt_pos.mpr (hp z hz)).ne'
    exact (g.fst.contDiffOn.fun_div hs hn).prodMk (g.snd.contDiffOn.fun_div hs hn)
  have a := u d (fun _ hz => hz.1)
  have b' := u r (fun _ hz => hz.2)
  exact ((a.fst.mul b'.fst).sub (a.snd.mul b'.snd.neg)).prodMk
    ((a.snd.mul b'.fst).add (a.fst.mul b'.snd.neg))

theorem cf31A5OriginalUnqualifiedEscapingPhase_zero31
    (hTwo : m-F.grounds.card+1 = 2) (e : ↥G.arcs)
    (j : {j : Fin m // j ∉ F.grounds}) (hE : e.val.2 = .inr j.val)
    (x : CF31A5InnerAmbient31 F) :
    let z : CF31A5PositiveAmbient31 F := (x,0)
    z ∈ cf31A5OriginalUnqualifiedPairOpen31 F ha hAll e ∧
      cf31A5OriginalUnqualifiedEscapingPhase31 F ha hAll e z = (1,0) := by
  intro z
  let d := cf31A5CodimDirectPair31 e
  let r := cf31A5CodimReflectedPair31 e
  let ε : ℝ := (-1:ℝ)^F.before
  let a := cf31UnitPhase ((-ε,0) : ℝ × ℝ)
  have hT : cf31A5CodimTargetLabel31 e = .inr (.inr j.val) := by
    unfold cf31A5CodimTargetLabel31
    rw [hE]
  have hd : cf31A5OriginalUnqualifiedPairGap31 F ha hAll d z = (-ε,0) :=
    cf31A5OriginalUnqualifiedMixedPairGap_zero31 F ha hAll hTwo x d trivial j hT
  have hr : cf31A5OriginalUnqualifiedPairGap31 F ha hAll r z = (-ε,0) :=
    cf31A5OriginalUnqualifiedMixedPairGap_zero31 F ha hAll hTwo x r trivial j hT
  have he : ε ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1:ℝ) ≠ 0))
  have hpos : 0 < radius ((-ε,0) : ℝ × ℝ) := by
    change 0 < (-ε)*(-ε) + (0:ℝ)*0
    rw [neg_mul_neg,mul_zero,add_zero]
    exact mul_self_pos.mpr he
  constructor
  · change (0 < radius (cf31A5OriginalUnqualifiedPairGap31 F ha hAll d z)) ∧
      (0 < radius (cf31A5OriginalUnqualifiedPairGap31 F ha hAll r z))
    rw [hd,hr]
    exact ⟨hpos,hpos⟩
  · change cf31PhaseMul (cf31UnitPhase (cf31A5OriginalUnqualifiedPairGap31 F ha hAll d z))
      (bar (cf31UnitPhase (cf31A5OriginalUnqualifiedPairGap31 F ha hAll r z))) = (1,0)
    rw [hd,hr]
    have hu : radius a = 1 := cf31UnitPhase_radius _ hpos
    apply Prod.ext
    · change a.1*a.1-a.2*(-a.2) = 1
      calc
        _ = radius a := by
          change a.1*a.1-a.2*(-a.2) = a.1*a.1+a.2*a.2
          ring
        _ = 1 := hu
    · change a.2*a.1+a.1*(-a.2) = 0
      ring

theorem cf31A5OriginalUnqualifiedEscapingPhase_inwardRead31 (e : ↥G.arcs)
    (z : cf31A5OriginalUnqualifiedGapOpen31 F) (hr : 0 < z.val.2) :
    cf31A5OriginalUnqualifiedEscapingPhase31 F ha hAll e z.val =
      cf31ARRTWOriginalCodimPhase31 e
        (cf31ARRTWOpenEllipsoid31 (cf31A5OriginalUnqualifiedInwardConfig31 F ha hAll z hr)) := by
  let U := cf31A5OriginalUnqualifiedInwardConfig31 F ha hAll z hr
  let d := cf31A5CodimDirectPair31 e
  let r := cf31A5CodimReflectedPair31 e
  let w := cf31ARRTWOpenEllipsoid31 U
  change cf31PhaseMul (cf31UnitPhase (cf31A5OriginalUnqualifiedPairGap31 F ha hAll d z.val))
      (bar (cf31UnitPhase (cf31A5OriginalUnqualifiedPairGap31 F ha hAll r z.val))) =
    cf31PhaseMul (cf31ARRTWPairDirection31 d (w (cf31ARRTWPairSubset31 d)))
      (bar (cf31ARRTWPairDirection31 r (w (cf31ARRTWPairSubset31 r))))
  rw [cf31ARRTWOpenPairDirection31,cf31ARRTWOpenPairDirection31]
  unfold cf31A5OriginalUnqualifiedPairGap31
  rw [cf31A5OriginalUnqualifiedRawDoubled_inwardRead31 F ha hAll z hr]
  rfl

#print axioms cf31A5OriginalUnqualifiedPairOpen_isOpen31
#print axioms cf31A5OriginalUnqualifiedEscapingPhase_contDiffOn31
#print axioms cf31A5OriginalUnqualifiedEscapingPhase_zero31
#print axioms cf31A5OriginalUnqualifiedEscapingPhase_inwardRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
