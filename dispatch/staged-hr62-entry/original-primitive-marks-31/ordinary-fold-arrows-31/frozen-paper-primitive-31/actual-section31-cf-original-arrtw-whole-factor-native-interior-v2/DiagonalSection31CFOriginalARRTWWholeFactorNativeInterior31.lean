import HigherReconstruction.DiagonalSection31CFOriginalARRTWWholeShapeContinuous31
import Batteries.Tactic.OpenPrivate

/-! The exact open stratum of the canonical all-subset ARRTW closure.
If the whole factor is strict, all the actual smaller factors are
uniquely determined by its true normalized coordinates. The recovery
is by continuity and density, not by assuming an open embedding. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open private cf31ARRTWOpenClusterToRaw31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31

variable {b n : ℕ}

theorem cf31ARRTWStrictWhole_factorRead31
    (S : CF31ARRTWRetainedSubset31 b n) (j : ↥S.val) (w : CF31ARRTWEllipsoidProduct31 b n)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n) (hs : w ∈ cf31ARRTWStrictWhole31 b n) :
    (w S).val j = cf31ARRTWClusterShape31 S.val (cf31ARRTWWholeTuple31 w) j.val := by
  let X := CF31ARRTWEllipsoidProduct31 b n
  let O : Set X := cf31ARRTWStrictWhole31 b n
  let R : Set X := Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=n))
  let F : X → ℝ × ℝ := fun v => (v S).val j
  let H : X → ℝ × ℝ := fun v => cf31ARRTWClusterShape31 S.val (cf31ARRTWWholeTuple31 v) j.val
  have hval : Continuous (fun v : CF31ARRTWEllipsoid (↥S.val) => v.val) := by
    unfold cf31ARRTWEllipsoidTopology31
    exact continuous_induced_dom
  have hF : Continuous F := (continuous_apply j).comp (hval.comp (continuous_apply S))
  have hH : ContinuousOn H O := cf31ARRTWStrictWhole_shapeContinuous31 S j
  have eq : Set.EqOn F H (O ∩ R) := by
    intro v hv
    obtain ⟨U,hU⟩ := hv.2
    subst v
    exact (cf31ARRTWOpenEllipsoid_at31 U S j).trans
      (congrArg (fun u => cf31ARRTWClusterShape31 S.val u j.val)
        (funext (cf31ARRTWOpenEllipsoid_wholeRead31 U)).symm)
  have hd : O ∩ closure R ⊆ closure (O ∩ R) := by
    intro v hv
    exact cf31ARRTWStrictWhole_isOpen31.inter_closure hv
  have e : Set.EqOn F H (O ∩ closure R) :=
    eq.of_subset_closure hF.continuousOn (hH.mono Set.inter_subset_left)
      (fun _ hz => ⟨hz.1,subset_closure hz.2⟩) hd
  exact e (show w ∈ O ∩ closure R from ⟨hs,hw⟩)

theorem cf31ARRTWStrictWhole_reconstruct31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n) (hs : w ∈ cf31ARRTWStrictWhole31 b n) :
    cf31ARRTWOpenEllipsoid31 (cf31ARRTWOriginalOpenDouble_toConfig31
      (cf31ARRTWStrictWhole_toDouble31 w hw hs)) = w := by
  let d := cf31ARRTWStrictWhole_toDouble31 w hw hs
  let U := cf31ARRTWOriginalOpenDouble_toConfig31 d
  have hU : cf31DoubleOpenPoint U = cf31ARRTWWholeTuple31 w :=
    cf31ARRTWOriginalOpenDouble_roundtrip31 d
  change cf31ARRTWOpenEllipsoid31 U = w
  funext S
  apply Subtype.ext
  funext j
  exact (cf31ARRTWOpenEllipsoid_at31 U S j).trans
    ((cf31ARRTWOpenClusterToRaw31 U S.val ⟨j.val,j.property⟩ j.val).trans
      ((congrArg (fun u => cf31ARRTWClusterShape31 S.val u j.val) hU).trans
        (cf31ARRTWStrictWhole_factorRead31 S j w hw hs).symm))

theorem cf31ARRTWStrictWhole_range31 :
    cf31ARRTWStrictWhole31 b n ∩ cf31ARRTWOpenEllipsoidClosure31 b n =
      Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=n)) := by
  ext w
  constructor
  · intro h
    exact ⟨_,cf31ARRTWStrictWhole_reconstruct31 w h.2 h.1⟩
  · rintro ⟨U,rfl⟩
    exact ⟨cf31ARRTWOpenEllipsoid_memStrictWhole31 U,subset_closure ⟨U,rfl⟩⟩

#print axioms cf31ARRTWStrictWhole_factorRead31
#print axioms cf31ARRTWStrictWhole_reconstruct31
#print axioms cf31ARRTWStrictWhole_range31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
