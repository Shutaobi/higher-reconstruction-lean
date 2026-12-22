import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialVariableOuterMixedRadius31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedEscapingPhase31

/-! On the variable outer coordinates of the original all-aerial S₂
insertion, a departing arc has the same ordered direct and reflected
horizontal gap at the zero face. The actual old retained rank is
not replaced by an integer-distance bound. At the rank section the
whole signed phase, not just its boundary value, is the previous
checked dirty-collar phase. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

def cf31A5OriginalVariableOuterPairGap31
    (y : Fin (m-F.grounds.card+1) → ℝ) (p : CFDoubleOpenPair31 b m)
    (z : CF31A5PositiveAmbient31 F) : ℝ × ℝ :=
  cf31A5OriginalVariableOuterDoubled31 F ha hAll y z p.val.1 -
  cf31A5OriginalVariableOuterDoubled31 F ha hAll y z p.val.2

def cf31A5OriginalVariableOuterEscapingPhase31
    (y : Fin (m-F.grounds.card+1) → ℝ) (e : ↥G.arcs)
    (z : CF31A5PositiveAmbient31 F) : ℝ × ℝ :=
  cf31PhaseMul (cf31UnitPhase
    (cf31A5OriginalVariableOuterPairGap31 F ha hAll y (cf31A5CodimDirectPair31 e) z))
    (bar (cf31UnitPhase
      (cf31A5OriginalVariableOuterPairGap31 F ha hAll y (cf31A5CodimReflectedPair31 e) z)))

private theorem cf31A5OriginalVariableOuterPairGap_rank31
    (p : CFDoubleOpenPair31 b m) (z : CF31A5PositiveAmbient31 F) :
    cf31A5OriginalVariableOuterPairGap31 F ha hAll (fun i => (i.val : ℝ)) p z =
      cf31A5OriginalUnqualifiedPairGap31 F ha hAll p z := by
  unfold cf31A5OriginalVariableOuterPairGap31 cf31A5OriginalUnqualifiedPairGap31
  rw [cf31A5OriginalVariableOuterDoubled_rankSection31 F ha hAll z]

theorem cf31A5OriginalVariableOuterEscapingPhase_rank31
    (e : ↥G.arcs) (z : CF31A5PositiveAmbient31 F) :
    cf31A5OriginalVariableOuterEscapingPhase31 F ha hAll (fun i => (i.val : ℝ)) e z =
      cf31A5OriginalUnqualifiedEscapingPhase31 F ha hAll e z := by
  unfold cf31A5OriginalVariableOuterEscapingPhase31 cf31A5OriginalUnqualifiedEscapingPhase31
  rw [cf31A5OriginalVariableOuterPairGap_rank31 F ha hAll (cf31A5CodimDirectPair31 e) z,
    cf31A5OriginalVariableOuterPairGap_rank31 F ha hAll (cf31A5CodimReflectedPair31 e) z]

private theorem cf31A5OriginalVariableOuterEscapingGap_zero31
    (y : Fin (m-F.grounds.card+1) → ℝ)
    (j : {j : Fin m // j ∉ F.grounds}) (p : CFDoubleOpenPair31 b m)
    (hi : cf31A5OriginalDoubledQuotientRank31 F p.val.1 = cfRealExactGroundMark31 F)
    (hf : p.val.2 = .inr (.inr j.val)) (x : CF31A5InnerAmbient31 F) :
    cf31A5OriginalVariableOuterPairGap31 F ha hAll y p (x,(0:ℝ)) =
      (y (cfRealExactGroundMark31 F) - y (cfRealExactGroundOutside31 F j),0) := by
  have hq : cf31A5OriginalDoubledQuotientRank31 F p.val.2 = cfRealExactGroundOutside31 F j := by
    rw [hf]
    simp only [cf31A5OriginalDoubledQuotientRank31,dif_neg j.property]
  unfold cf31A5OriginalVariableOuterPairGap31
  rw [cf31A5OriginalVariableOuterDoubled_zeroRead31 F ha hAll y x p.val.1,
    cf31A5OriginalVariableOuterDoubled_zeroRead31 F ha hAll y x p.val.2,hi,hq]
  apply Prod.ext
  · rfl
  · exact sub_zero (0:ℝ)

theorem cf31A5OriginalVariableOuterEscapingPhase_zero31
    (y : Fin (m-F.grounds.card+1) → ℝ) (hy : StrictMono y)
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (x : CF31A5InnerAmbient31 F) :
    let z : CF31A5PositiveAmbient31 F := (x,0)
    (0 < radius (cf31A5OriginalVariableOuterPairGap31 F ha hAll y (cf31A5CodimDirectPair31 e) z) ∧
      0 < radius (cf31A5OriginalVariableOuterPairGap31 F ha hAll y (cf31A5CodimReflectedPair31 e) z)) ∧
    cf31A5OriginalVariableOuterEscapingPhase31 F ha hAll y e z = (1,0) := by
  intro z
  let d := cf31A5CodimDirectPair31 e
  let r := cf31A5CodimReflectedPair31 e
  let v : ℝ := y (cfRealExactGroundMark31 F) - y (cfRealExactGroundOutside31 F j)
  let a := cf31UnitPhase (v,0)
  have ht : cf31A5CodimTargetLabel31 e = .inr (.inr j.val) := by
    unfold cf31A5CodimTargetLabel31
    rw [he]
  have hR' : cf31A5OriginalDoubledQuotientRank31 F (.inr (.inr j.val)) ≠
      cf31A5OriginalDoubledQuotientRank31 F (.inl e.val.1) :=
    cf31A5OriginalVariableOuterQuotientRank_ne31 F (.inr (.inr j.val)) (.inl e.val.1)
      j.property (by intro h; cases h)
  have hR : cfRealExactGroundOutside31 F j ≠ cfRealExactGroundMark31 F := by
    have hset : cf31A5OriginalDoubledQuotientRank31 F (.inr (.inr j.val)) =
        cfRealExactGroundOutside31 F j := by
      simp only [cf31A5OriginalDoubledQuotientRank31,dif_neg j.property]
    rw [hset] at hR'
    exact hR'
  have hv : v ≠ 0 := sub_ne_zero.mpr fun h => hR ((hy.injective h).symm)
  have hp : 0 < radius ((v,0) : ℝ × ℝ) := by
    change 0 < v*v + (0:ℝ)*0
    rw [mul_zero,add_zero]
    exact mul_self_pos.mpr hv
  have hd : cf31A5OriginalVariableOuterPairGap31 F ha hAll y d z = (v,0) :=
    cf31A5OriginalVariableOuterEscapingGap_zero31 F ha hAll y j d rfl ht x
  have hr : cf31A5OriginalVariableOuterPairGap31 F ha hAll y r z = (v,0) :=
    cf31A5OriginalVariableOuterEscapingGap_zero31 F ha hAll y j r rfl ht x
  constructor
  · change 0 < radius (cf31A5OriginalVariableOuterPairGap31 F ha hAll y d z) ∧
        0 < radius (cf31A5OriginalVariableOuterPairGap31 F ha hAll y r z)
    rw [hd,hr]
    exact ⟨hp,hp⟩
  · change cf31PhaseMul
      (cf31UnitPhase (cf31A5OriginalVariableOuterPairGap31 F ha hAll y d z))
      (bar (cf31UnitPhase (cf31A5OriginalVariableOuterPairGap31 F ha hAll y r z))) = (1,0)
    rw [hd,hr]
    have hu : radius a = 1 := cf31UnitPhase_radius _ hp
    apply Prod.ext
    · change a.1*a.1-a.2*(-a.2) = 1
      calc
        _ = radius a := by
          change a.1*a.1-a.2*(-a.2) = a.1*a.1+a.2*a.2
          ring
        _ = 1 := hu
    · change a.2*a.1+a.1*(-a.2) = 0
      ring

#print axioms cf31A5OriginalVariableOuterEscapingPhase_rank31
#print axioms cf31A5OriginalVariableOuterEscapingPhase_zero31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
