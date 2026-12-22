import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialTwoGroundOuter31
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Normal column of the original all-aerial S₂ first-aerial chart.
The factor configurations remain fixed. We differentiate the actual
normalized original insertion on its genuine positive admissibility
interval, not an assumed Jacobian or an invented boundary chart.
All retained slots are constant in the normal; only the original
outside ground row has the reciprocal derivative. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (x : (cfRealNearInner31 F h).X (K:=ℝ)) (y : (cfRealNearOuter31 F h).X (K:=ℝ))

def cf31A5AllAerialPrintedNormal31 (δ : ℝ)
    (gaps : ∀ t : ℝ, 0 < t → t < δ →
      cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
        x y (cfRealExactGroundMark31 F) t) (t : ℝ) : Chart ℝ b m :=
  if ht : 0 < t ∧ t < δ then
    cfNormalizeAffineRaw31 (cfRealActualNearConfig31 F h x y t ht.1 (gaps t ht.1 ht.2))
  else 0

theorem cf31A5AllAerialPrintedNormal_fixedAir31
    (hAll : F.aerials = Finset.univ) (δ ρ : ℝ) (hρ : 0 < ρ) (hδρ : ρ < δ)
    (gaps : ∀ t : ℝ, 0 < t → t < δ →
      cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
        x y (cfRealExactGroundMark31 F) t) (i : Fin b) (v : Bool) :
    HasDerivAt (fun t : ℝ => cf31A5AllAerialPrintedNormal31 F h x y δ gaps t (.inl (i,v))) 0 ρ := by
  have hi : i.succ ∈ F.aerials := by
    rw [hAll]
    exact Finset.mem_univ _
  let p := cfRealFactorPoint31 (cfRealNearInner31 F h) x
    (.inl ((cfActualRealFaceLabels31 F).ia.symm ⟨i.succ,hi⟩))
  let c : ℝ := if v then p.2 else p.1
  have e : (fun t : ℝ => cf31A5AllAerialPrintedNormal31 F h x y δ gaps t (.inl (i,v)))
      =ᶠ[𝓝 ρ] (fun _ => c) := by
    filter_upwards [Ioo_mem_nhds hρ hδρ] with t ht
    have ha := (cf31A5AllAerialTwoGroundOuter_normalizedRead31 F h x y hAll t ht.1
      (gaps t ht.1 ht.2)).1 i.succ hi
    unfold cf31A5AllAerialPrintedNormal31
    rw [dif_pos (show 0<t ∧ t<δ from ht)]
    cases v
    · exact congrArg Prod.fst ha
    · exact congrArg Prod.snd ha
  exact e.hasDerivAt_iff.mpr (hasDerivAt_const ρ c)

theorem cf31A5AllAerialPrintedNormal_fixedGround31
    (hAll : F.aerials = Finset.univ) (δ ρ : ℝ) (hρ : 0 < ρ) (hδρ : ρ < δ)
    (gaps : ∀ t : ℝ, 0 < t → t < δ →
      cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
        x y (cfRealExactGroundMark31 F) t) (j : Fin m) (hj : j ∈ F.grounds) :
    HasDerivAt (fun t : ℝ => cf31A5AllAerialPrintedNormal31 F h x y δ gaps t (.inr j)) 0 ρ := by
  let c := (cfRealFactorPoint31 (cfRealNearInner31 F h) x
    (.inr ((cfActualRealFaceLabels31 F).ig.symm ⟨j,hj⟩))).1
  have e : (fun t : ℝ => cf31A5AllAerialPrintedNormal31 F h x y δ gaps t (.inr j))
      =ᶠ[𝓝 ρ] (fun _ => c) := by
    filter_upwards [Ioo_mem_nhds hρ hδρ] with t ht
    unfold cf31A5AllAerialPrintedNormal31
    rw [dif_pos (show 0<t ∧ t<δ from ht)]
    exact (cf31A5AllAerialTwoGroundOuter_normalizedRead31 F h x y hAll t ht.1
      (gaps t ht.1 ht.2)).2.1 j hj
  exact e.hasDerivAt_iff.mpr (hasDerivAt_const ρ c)

theorem cf31A5AllAerialPrintedNormal_outsideGround31
    (hAll : F.aerials = Finset.univ) (δ ρ : ℝ) (hρ : 0 < ρ) (hδρ : ρ < δ)
    (gaps : ∀ t : ℝ, 0 < t → t < δ →
      cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
        x y (cfRealExactGroundMark31 F) t) (j : {j : Fin m // j ∉ F.grounds}) :
    HasDerivAt (fun t : ℝ => cf31A5AllAerialPrintedNormal31 F h x y δ gaps t (.inr j.val))
      (-((-1 : ℝ)^F.before) / (ρ^2)) ρ := by
  let ε : ℝ := (-1 : ℝ)^F.before
  have e : (fun t : ℝ => cf31A5AllAerialPrintedNormal31 F h x y δ gaps t (.inr j.val))
      =ᶠ[𝓝 ρ] (fun t => ε/t) := by
    filter_upwards [Ioo_mem_nhds hρ hδρ] with t ht
    unfold cf31A5AllAerialPrintedNormal31
    rw [dif_pos (show 0<t ∧ t<δ from ht)]
    exact (cf31A5AllAerialTwoGroundOuter_normalizedRead31 F h x y hAll t ht.1
      (gaps t ht.1 ht.2)).2.2 j
  have hd : HasDerivAt (fun t : ℝ => ε/t) (-(ε/(ρ^2))) ρ := by
    simpa only [div_eq_mul_inv,mul_neg] using
      (hasDerivAt_inv hρ.ne').const_mul ε
  exact e.hasDerivAt_iff.mpr (by simpa only [neg_div] using hd)

#print axioms cf31A5AllAerialPrintedNormal_fixedAir31
#print axioms cf31A5AllAerialPrintedNormal_fixedGround31
#print axioms cf31A5AllAerialPrintedNormal_outsideGround31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
