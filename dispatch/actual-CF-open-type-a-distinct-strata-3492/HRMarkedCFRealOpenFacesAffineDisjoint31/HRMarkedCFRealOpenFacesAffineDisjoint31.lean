import HigherReconstruction.HRMarkedCFRealOpenFacesAffineCenter31

/-! The actual open Type-(a) stratum has uniquely recoverable
labels in a positive affine class of its zero parent. Distinct
closed compactification strata can intersect at nested corners;
this certificate is only for the original open strata with genuine
noncolliding factor configurations. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {b m : ℕ} {G : Codim b m} {F H : RealFace G}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

private theorem cfRealFace_labels_ext31 (ha : H.aerials = F.aerials)
    (hg : H.grounds = F.grounds) (hb : H.before = F.before) : H = F := by
  cases H
  cases F
  simp_all

variable (h : F.Clean) (g : H.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
  (u : (cfRealNearInner31 H g).X (K:=K)) (v : (cfRealNearOuter31 H g).X (K:=K))
  (a s : K) (hs : 0<s)
  (eq : ∀ j, cfRealNearParentPoint31 H g u v 0 j =
    cfAffinePoint31 a s (cfRealNearParentPoint31 F h x y 0 j))

include eq hs in
theorem cfRealOpenFacesAffine_ground31 (i : Fin m) : i ∈ H.grounds ↔ i ∈ F.grounds := by
  have e : (cfRealNearParentPoint31 H g u v 0 (.inr i)).1 =
      a+s*(cfRealNearParentPoint31 F h x y 0 (.inr i)).1 :=
    congrArg (fun p : K × K => p.1) (eq (.inr i))
  rw [← cfRealOpenFaceZeroGround_center31 H g u v i,← cfRealOpenFaceZeroGround_center31 F h x y i,
    e,cfRealOpenFacesAffine_center31 h g x y u v a s hs eq]
  constructor
  · intro he
    exact mul_left_cancel₀ (ne_of_gt hs) (add_left_cancel he)
  · intro he
    rw [he]

include eq hs in
theorem cfRealOpenFacesAffine_before31 (i : Fin m) : i.val < H.before ↔ i.val < F.before := by
  have e : (cfRealNearParentPoint31 H g u v 0 (.inr i)).1 =
      a+s*(cfRealNearParentPoint31 F h x y 0 (.inr i)).1 :=
    congrArg (fun p : K × K => p.1) (eq (.inr i))
  rw [← cfRealOpenFaceZeroGround_before31 H g u v i,← cfRealOpenFaceZeroGround_before31 F h x y i,
    e,cfRealOpenFacesAffine_center31 h g x y u v a s hs eq]
  constructor
  · intro he
    by_contra! nh
    exact (not_lt_of_ge (add_le_add_left (mul_le_mul_of_nonneg_left nh (le_of_lt hs)) a)) he
  · intro he
    exact add_lt_add_left (mul_lt_mul_of_pos_left he hs) a

include eq hs in
theorem cfRealOpenFacesAffine_eq31 : H = F := by
  apply cfRealFace_labels_ext31
  · exact Finset.ext fun i => cfRealOpenFacesAffine_air31 h g x y u v a s hs eq i
  · exact Finset.ext fun i => cfRealOpenFacesAffine_ground31 h g x y u v a s hs eq i
  · have hf : F.before ≤ m := by have b := F.prefix_bound; omega
    have hg : H.before ≤ m := by have b := H.prefix_bound; omega
    rcases lt_trichotomy H.before F.before with hh|e|hh
    · let i : Fin m := ⟨H.before,hh.trans_le hf⟩
      have bad := (cfRealOpenFacesAffine_before31 h g x y u v a s hs eq i).mpr hh
      exact (lt_irrefl _ bad).elim
    · exact e
    · let i : Fin m := ⟨F.before,hh.trans_le hg⟩
      have bad := (cfRealOpenFacesAffine_before31 h g x y u v a s hs eq i).mp hh
      exact (lt_irrefl _ bad).elim

#print axioms cfRealOpenFacesAffine_ground31
#print axioms cfRealOpenFacesAffine_before31
#print axioms cfRealOpenFacesAffine_eq31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
