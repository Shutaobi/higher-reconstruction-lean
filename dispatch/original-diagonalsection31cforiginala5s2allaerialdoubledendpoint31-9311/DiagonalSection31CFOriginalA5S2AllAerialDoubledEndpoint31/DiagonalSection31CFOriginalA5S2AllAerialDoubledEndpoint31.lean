import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialTwoGroundOuter31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedGraftFactor31
import Batteries.Tactic.OpenPrivate

/-! Literal raw path of the all-aerial real-face collar in the
published doubled labels, extended before ellipsoid normalization.
All the original aerial copies and the actual consecutive inner
ground block meet at the same marked real center. A retained factor
which also contains an actual outside ground label has positive
Euclidean radius even at zero scale. This is not global atlas or
Stokes data. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

open private cf31A5ZeroAirFactorGround31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialTwoGroundOuter31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (x : (cfRealNearInner31 F h).X (K:=ℝ)) (y : (cfRealNearOuter31 F h).X (K:=ℝ))

def cf31A5AllAerialRawDoubledCollar31 (r : ℝ) : CFDoubleLabels31 b m → ℝ × ℝ
  | .inl i => cfRealNearParentPoint31 F h x y r (.inl i)
  | .inr (.inl i) => bar (cfRealNearParentPoint31 F h x y r (.inl i))
  | .inr (.inr j) => ((cfRealNearParentPoint31 F h x y r (.inr j)).1,0)

theorem cf31A5AllAerialRawDoubledCollar_positive31 (r : ℝ) (hr : 0 < r)
    (gaps : cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      x y (cfRealExactGroundMark31 F) r) :
    cf31A5AllAerialRawDoubledCollar31 F h x y r =
      cf31DoubleOpenPoint (cfRealActualNearConfig31 F h x y r hr gaps) := by
  funext i
  rcases i with i | (i | i) <;> rfl

def cf31A5AllAerialCollarClusterLabel31 : CFDoubleLabels31 b m → Prop
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr j) => j ∈ F.grounds

theorem cf31A5AllAerialRawDoubledCollar_zeroInside31
    (hAll : F.aerials = Finset.univ) (i : CFDoubleLabels31 b m)
    (hi : cf31A5AllAerialCollarClusterLabel31 F i) :
    cf31A5AllAerialRawDoubledCollar31 F h x y 0 i = (cfRealNearCenter31 F h y,0) := by
  have all (k : Fin (b+1)) : k ∈ F.aerials := by
    rw [hAll]
    exact Finset.mem_univ _
  rcases i with i | (i | i)
  · change cfRealNearParentPoint31 F h x y 0 (.inl i) = _
    rw [cfRealNearParentAir_inner31 F h x y 0 i (all i)]
    simp only [cfAffinePoint31,zero_mul,add_zero]
  · change bar (cfRealNearParentPoint31 F h x y 0 (.inl i)) = _
    rw [cfRealNearParentAir_inner31 F h x y 0 i (all i)]
    simp only [cfAffinePoint31,zero_mul,add_zero,bar,neg_zero]
  · change ((cfRealNearParentPoint31 F h x y 0 (.inr i)).1,0) = _
    rw [cfRealNearParentGround_inner31 F h x y 0 i hi,zero_mul,add_zero]

theorem cf31A5AllAerialRawDoubledCollar_zeroOutside31
    (hAll : F.aerials = Finset.univ) (j : {j : Fin m // j ∉ F.grounds}) :
    cf31A5AllAerialRawDoubledCollar31 F h x y 0 (.inr (.inr j.val)) ≠
      (cfRealNearCenter31 F h y,0) := by
  let T := cfRealNearOuter31 F h
  have a0 : b+1-F.aerials.card = 0 := by
    rw [hAll,Finset.card_univ,Fintype.card_fin,Nat.sub_self]
  let mark := cfRealExactGroundMark31 F
  let out := cfRealExactGroundOutside31 F j
  have gmark : cfRealNearCenter31 F h y = (F.before : ℝ) := by
    change (cfRealFactorPoint31 T y (.inr mark)).1 = _
    rw [(cf31A5ZeroAirFactorGround31 T y a0 mark).2]
    exact congrArg (fun r : ℕ => (r : ℝ)) (cfRealExactGroundMark_rank31 F)
  have gout : (cfRealNearParentPoint31 F h x y 0 (.inr j.val)).1 = (out.val : ℝ) :=
    (cfRealNearParentGround_outer31 F h x y 0 j.val j.property).trans
      (cf31A5ZeroAirFactorGround31 T y a0 out).2
  have hne : out.val ≠ F.before := (cfRealExactGroundOutside_rank31 F j).1
  intro he
  have e := congrArg (fun p : ℝ × ℝ => p.1) he
  change (cfRealNearParentPoint31 F h x y 0 (.inr j.val)).1 = cfRealNearCenter31 F h y at e
  rw [gout,gmark] at e
  exact hne (Nat.cast_inj.mp e)

theorem cf31A5AllAerialRawDoubledCollar_zeroMixedRadius31
    (hAll : F.aerials = Finset.univ) (S : CF31ARRTWRetainedSubset31 b m)
    (i : ↥S.val) (hi : cf31A5AllAerialCollarClusterLabel31 F i.val)
    (j : {j : Fin m // j ∉ F.grounds}) (hj : .inr (.inr j.val) ∈ S.val) :
    0 < cf31ARRTWClusterRadius31 S.val (cf31A5AllAerialRawDoubledCollar31 F h x y 0) := by
  apply cf31ARRTWLeafClusterRadius_pos31 S (cf31A5AllAerialRawDoubledCollar31 F h x y 0)
    ⟨.inr (.inr j.val),hj⟩ i
  rw [cf31A5AllAerialRawDoubledCollar_zeroInside31 F h x y hAll i.val hi]
  exact cf31A5AllAerialRawDoubledCollar_zeroOutside31 F h x y hAll j

#print axioms cf31A5AllAerialRawDoubledCollar_positive31
#print axioms cf31A5AllAerialRawDoubledCollar_zeroInside31
#print axioms cf31A5AllAerialRawDoubledCollar_zeroOutside31
#print axioms cf31A5AllAerialRawDoubledCollar_zeroMixedRadius31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
