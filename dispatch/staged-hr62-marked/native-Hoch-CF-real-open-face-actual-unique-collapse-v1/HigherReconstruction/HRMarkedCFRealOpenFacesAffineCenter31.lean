import HigherReconstruction.HRMarkedCFRealOpenFaceZeroLabels31
import HigherReconstruction.HRMarkedCFRealGroundCollarCoordinates31

/-! Distinct candidate open real-face labels cannot hide a second
collapsed center in the same positive-affine parent limit.
If an aerial collapses, its genuine zero height detects the marked
point. If not, cleanliness forces two consecutive ground labels and
their genuine duplicate position detects the mark. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {b m : ℕ} {G : Codim b m} {F H : RealFace G}
variable (h : F.Clean) (g : H.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
  (u : (cfRealNearInner31 H g).X (K:=K)) (v : (cfRealNearOuter31 H g).X (K:=K))
  (a s : K) (hs : 0<s)
  (eq : ∀ j, cfRealNearParentPoint31 H g u v 0 j =
    cfAffinePoint31 a s (cfRealNearParentPoint31 F h x y 0 j))
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

include eq hs in
theorem cfRealOpenFacesAffine_air31 (i : Fin (b+1)) : i ∈ H.aerials ↔ i ∈ F.aerials := by
  rw [← cfRealOpenFaceZeroAir_label31 H g u v i,← cfRealOpenFaceZeroAir_label31 F h x y i,eq]
  change s*(cfRealNearParentPoint31 F h x y 0 (.inl i)).2 = 0 ↔ _
  rw [mul_eq_zero]
  simp [ne_of_gt hs]

include eq hs in
theorem cfRealOpenFacesAffine_center31 :
    cfRealNearCenter31 H g v = a+s*cfRealNearCenter31 F h y := by
  by_cases nonempty : F.aerials.Nonempty
  · obtain ⟨i,hi⟩ := nonempty
    have ho := (cfRealOpenFacesAffine_air31 h g x y u v a s hs eq i).mpr hi
    have e := congrArg (fun p : K × K => p.1) (eq (.inl i))
    rw [cfRealOpenFaceZeroAir_center31 H g u v i ho,cfRealOpenFaceZeroAir_center31 F h x y i hi] at e
    exact e
  · have h₀ : F.aerials.card=0 := by
      by_contra he
      exact nonempty (Finset.card_pos.mp (Nat.pos_of_ne_zero he))
    let i := cfRealGroundCollarLabel31 F h h₀ 0
    let j := cfRealGroundCollarLabel31 F h h₀ 1
    have ij : i ≠ j := by
      intro e
      have vals := congrArg Fin.val e
      have lo : i.val=F.before+0 := cfRealGroundCollarLabel_rank31 F h h₀ 0
      have hi : j.val=F.before+1 := cfRealGroundCollarLabel_rank31 F h h₀ 1
      omega
    have p₀ := (cfRealOpenFaceZeroGround_center31 F h x y i).mpr
      (cfRealGroundCollarLabel_mem31 F h h₀ 0)
    have p₁ := (cfRealOpenFaceZeroGround_center31 F h x y j).mpr
      (cfRealGroundCollarLabel_mem31 F h h₀ 1)
    have ap (k : Fin m) : (cfRealNearParentPoint31 H g u v 0 (.inr k)).1 =
        a+s*(cfRealNearParentPoint31 F h x y 0 (.inr k)).1 :=
      congrArg (fun p : K × K => p.1) (eq (.inr k))
    have duplicate : (cfRealNearParentPoint31 H g u v 0 (.inr i)).1 =
        (cfRealNearParentPoint31 H g u v 0 (.inr j)).1 := by rw [ap i,ap j,p₀,p₁]
    have hi := ((cfRealOpenFaceZeroGround_collision31 H g u v ij).mp duplicate).1
    have e := (cfRealOpenFaceZeroGround_center31 H g u v i).mpr hi
    exact e.symm.trans ((ap i).trans (congrArg (fun z : K => a+s*z) p₀))

#print axioms cfRealOpenFacesAffine_air31
#print axioms cfRealOpenFacesAffine_center31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
