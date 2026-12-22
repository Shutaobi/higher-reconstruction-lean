import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialVariableOuterEscapingPhase31
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Batteries.Tactic.OpenPrivate

/-! The same two ordered gaps of the real all-aerial S₂ insertion
are explicit polynomial functions of the outer sites, the actual
inner coordinates, and the signed radius. In particular there is
no claim about differentiability of a merely topological atlas.
The exterior real target retains its original ordered index. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration

open private cf31A5OriginalVariableOuterPoint_outside31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialVariableOuterInsertion31
open private cf31A5OriginalUnqualifiedAerial_contDiff31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedRawSmooth31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

abbrev CF31A5VariableOuterSites31 := Fin (m-F.grounds.card+1) → ℝ

abbrev CF31A5VariableOuterAmbient31 :=
  CF31A5VariableOuterSites31 F × CF31A5PositiveAmbient31 F

private theorem cf31A5OriginalVariableOuterPoint_air31
    (y : CF31A5VariableOuterSites31 F) (x : CF31A5InnerAmbient31 F) (t : ℝ)
    (i : Fin (b+1)) :
    cf31A5OriginalVariableOuterPoint31 F ha hAll y x t (.inl i) =
      cfAffinePoint31 (y (cfRealExactGroundMark31 F)) t
        (aerial x (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll i)) := by
  have hi : i ∈ F.aerials := by rw [hAll]; exact Finset.mem_univ _
  change inside F.aerials F.grounds (.inl i) at hi
  unfold cf31A5OriginalVariableOuterPoint31 cfRealInsertPair31
  simp only [cfRealInsertionTag31,dif_pos hi,Sum.elim_inl]
  rfl

def cf31A5OriginalVariableOuterSignedGap31 (reflected : Bool) (i : Fin (b+1))
    (j : {j : Fin m // j ∉ F.grounds}) (z : CF31A5VariableOuterAmbient31 F) : ℝ × ℝ :=
  let a := aerial z.2.1 (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll i)
  let d := z.1 (cfRealExactGroundMark31 F) - z.1 (cfRealExactGroundOutside31 F j)
  (d + z.2.2 * a.1, if reflected then -(z.2.2 * a.2) else z.2.2 * a.2)

private theorem cf31A5OriginalVariableOuterSignedGap_target31
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val) :
    cf31A5CodimTargetLabel31 e = .inr (.inr j.val) := by
  unfold cf31A5CodimTargetLabel31
  rw [he]

theorem cf31A5OriginalVariableOuterDirectGap_read31
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (z : CF31A5VariableOuterAmbient31 F) :
    cf31A5OriginalVariableOuterPairGap31 F ha hAll z.1 (cf31A5CodimDirectPair31 e) z.2 =
      cf31A5OriginalVariableOuterSignedGap31 F ha hAll false e.val.1 j z := by
  let v := cf31A5OriginalVariableOuterDoubled31 F ha hAll z.1 z.2
  let c := z.1 (cfRealExactGroundMark31 F)
  let d := z.1 (cfRealExactGroundOutside31 F j)
  let a := aerial z.2.1 (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll e.val.1)
  let t := z.2.2
  change v (.inl e.val.1) - v (cf31A5CodimTargetLabel31 e) = (c-d+t*a.1,t*a.2)
  rw [cf31A5OriginalVariableOuterSignedGap_target31 F e j he]
  change cf31A5OriginalVariableOuterPoint31 F ha hAll z.1 z.2.1 t (.inl e.val.1) -
    ((cf31A5OriginalVariableOuterPoint31 F ha hAll z.1 z.2.1 t (.inr j.val)).1,0) = _
  rw [cf31A5OriginalVariableOuterPoint_air31 F ha hAll z.1 z.2.1 t e.val.1,
    cf31A5OriginalVariableOuterPoint_outside31 F ha hAll z.1 z.2.1 t j]
  apply Prod.ext
  · change c+t*a.1-d = c-d+t*a.1
    ring
  · change t*a.2-0 = t*a.2
    exact sub_zero _

theorem cf31A5OriginalVariableOuterReflectedGap_read31
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (z : CF31A5VariableOuterAmbient31 F) :
    cf31A5OriginalVariableOuterPairGap31 F ha hAll z.1 (cf31A5CodimReflectedPair31 e) z.2 =
      cf31A5OriginalVariableOuterSignedGap31 F ha hAll true e.val.1 j z := by
  let v := cf31A5OriginalVariableOuterDoubled31 F ha hAll z.1 z.2
  let c := z.1 (cfRealExactGroundMark31 F)
  let d := z.1 (cfRealExactGroundOutside31 F j)
  let a := aerial z.2.1 (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll e.val.1)
  let t := z.2.2
  change v (.inr (.inl e.val.1)) - v (cf31A5CodimTargetLabel31 e) = (c-d+t*a.1,-(t*a.2))
  rw [cf31A5OriginalVariableOuterSignedGap_target31 F e j he]
  change bar (cf31A5OriginalVariableOuterPoint31 F ha hAll z.1 z.2.1 t (.inl e.val.1)) -
    ((cf31A5OriginalVariableOuterPoint31 F ha hAll z.1 z.2.1 t (.inr j.val)).1,0) = _
  rw [cf31A5OriginalVariableOuterPoint_air31 F ha hAll z.1 z.2.1 t e.val.1,
    cf31A5OriginalVariableOuterPoint_outside31 F ha hAll z.1 z.2.1 t j]
  apply Prod.ext
  · change c+t*a.1-d = c-d+t*a.1
    ring
  · change -(t*a.2)-0 = -(t*a.2)
    exact sub_zero _

private theorem cf31A5OriginalVariableOuterSignedGap_contDiff31 {k : WithTop ℕ∞}
    (s : Bool) (i : Fin (b+1)) (j : {j : Fin m // j ∉ F.grounds}) :
    ContDiff ℝ k (cf31A5OriginalVariableOuterSignedGap31 F ha hAll s i j) := by
  let W := CF31A5VariableOuterAmbient31 F
  let Y := CF31A5VariableOuterSites31 F
  let D := CF31A5PositiveAmbient31 F
  let X := CF31A5InnerAmbient31 F
  have hy : ContDiff ℝ k (Prod.fst : W → Y) := contDiff_fst
  have hq : ContDiff ℝ k (Prod.snd : W → D) := contDiff_snd
  have hx : ContDiff ℝ k (fun z : W => z.2.1) := (contDiff_fst : ContDiff ℝ k (Prod.fst : D → X)).comp hq
  have hr : ContDiff ℝ k (fun z : W => z.2.2) := (contDiff_snd : ContDiff ℝ k (Prod.snd : D → ℝ)).comp hq
  have hy₀ : ContDiff ℝ k (fun z : W => z.1 (cfRealExactGroundMark31 F)) :=
    (contDiff_apply ℝ ℝ (cfRealExactGroundMark31 F)).comp hy
  have hy₁ : ContDiff ℝ k (fun z : W => z.1 (cfRealExactGroundOutside31 F j)) :=
    (contDiff_apply ℝ ℝ (cfRealExactGroundOutside31 F j)).comp hy
  have hA : ContDiff ℝ k (fun z : W => aerial z.2.1 (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll i)) :=
    (cf31A5OriginalUnqualifiedAerial_contDiff31 F
      (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll i)).comp hx
  have h₀ := (hy₀.sub hy₁).add (hr.mul hA.fst)
  have h₁ := hr.mul hA.snd
  cases s
  · exact h₀.prodMk h₁
  · exact h₀.prodMk h₁.neg

theorem cf31A5OriginalVariableOuterEscapingGaps_contDiff31 {k : WithTop ℕ∞}
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val) :
    ContDiff ℝ k (fun z : CF31A5VariableOuterAmbient31 F =>
      cf31A5OriginalVariableOuterPairGap31 F ha hAll z.1 (cf31A5CodimDirectPair31 e) z.2) ∧
    ContDiff ℝ k (fun z : CF31A5VariableOuterAmbient31 F =>
      cf31A5OriginalVariableOuterPairGap31 F ha hAll z.1 (cf31A5CodimReflectedPair31 e) z.2) := by
  constructor
  · rw [show (fun z : CF31A5VariableOuterAmbient31 F =>
        cf31A5OriginalVariableOuterPairGap31 F ha hAll z.1 (cf31A5CodimDirectPair31 e) z.2) =
        cf31A5OriginalVariableOuterSignedGap31 F ha hAll false e.val.1 j from
      funext (cf31A5OriginalVariableOuterDirectGap_read31 F ha hAll e j he)]
    exact cf31A5OriginalVariableOuterSignedGap_contDiff31 F ha hAll false e.val.1 j
  · rw [show (fun z : CF31A5VariableOuterAmbient31 F =>
        cf31A5OriginalVariableOuterPairGap31 F ha hAll z.1 (cf31A5CodimReflectedPair31 e) z.2) =
        cf31A5OriginalVariableOuterSignedGap31 F ha hAll true e.val.1 j from
      funext (cf31A5OriginalVariableOuterReflectedGap_read31 F ha hAll e j he)]
    exact cf31A5OriginalVariableOuterSignedGap_contDiff31 F ha hAll true e.val.1 j

#print axioms cf31A5OriginalVariableOuterDirectGap_read31
#print axioms cf31A5OriginalVariableOuterReflectedGap_read31
#print axioms cf31A5OriginalVariableOuterEscapingGaps_contDiff31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
