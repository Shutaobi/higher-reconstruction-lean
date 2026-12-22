import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31
import HigherReconstruction.DiagonalSection31CFOriginalMagnificationGraftPath31
import Batteries.Tactic.OpenPrivate

/-! All original leaves of one retained cluster (ARRTW §§3.3–3.5)
are transported together by their actual common prefix. Their shape
in the true product uses the full set of leaf labels, including
multiplicities when descendants coalesce. Only the common removed
prefix is required to have strictly positive radii; a residual
configuration requires only two distinct retained leaf positions. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped BigOperators

open private cf31ARRTWOpenClusterToRaw31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31
open private cf31ARRTWClusterShape_affine31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWNestedOverlap31
open private cf31ARRTWClusterResidualSquare_pos31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWAllSubsetEllipsoid31

variable {b n : ℕ}

/-- Separation at a single pair of leaves suffices. Other leaves in the
same node may agree at their child center, and are not removed. -/
theorem cf31ARRTWLeafClusterRadius_pos31 (B : CF31ARRTWRetainedSubset31 b n)
    (z : CFDoubleLabels31 b n → ℝ × ℝ)
    (i j : ↥B.val) (hij : z i.val ≠ z j.val) :
    0 < cf31ARRTWClusterRadius31 B.val z := by
  let a := cf31ARRTWClusterCenter31 B.val z
  have h : ∃ d ∈ B.val, z d ≠ a := by
    by_cases e : z i.val = a
    · exact ⟨j.val,j.property,fun f => hij (e.trans f.symm)⟩
    · exact ⟨i.val,i.property,e⟩
  obtain ⟨d,hd,he⟩ := h
  let s : CFDoubleLabels31 b n → ℝ := fun q => ((z q-a).1)^2 + ((z q-a).2)^2
  apply Real.sqrt_pos.mpr
  change 0 < ∑ q ∈ B.val, s q
  exact (cf31ARRTWClusterResidualSquare_pos31 B.val z d he).trans_le
    (Finset.single_le_sum (s:=B.val) (f:=s)
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hd)

/-- The literal retained factor of the original open tuple, evaluated
in its given complete graft paths. The common prefix can be dropped
exactly, simultaneously for all leaf labels of this factor. -/
theorem cf31ARRTWOpenEllipsoid_ofGraftPrefix31 (U : CFConfPlus31 ℝ b n)
    (B : CF31ARRTWRetainedSubset31 b n) (common : List CF31MagnifyingStep)
    (hp : ∀ a ∈ common, 0 < a.2)
    (branch : CFDoubleLabels31 b n → List CF31MagnifyingStep)
    (read : ∀ p ∈ B.val, cf31DoubleOpenPoint U p = cf31GraftPath (common ++ branch p) 0)
    (j : ↥B.val) :
    (cf31ARRTWOpenEllipsoid31 U B).val j =
      cf31ARRTWClusterShape31 B.val (fun p => cf31GraftPath (branch p) 0) j.val := by
  let z : CFDoubleLabels31 b n → ℝ × ℝ := fun p => cf31GraftPath (branch p) 0
  let q : ℝ := cf31GraftScale common
  let a : ℝ × ℝ := cf31GraftPath common 0
  let v : CFDoubleLabels31 b n → ℝ × ℝ := fun p => a + q • z p
  let u := cf31DoubleOpenPoint U
  have hr (p : CFDoubleLabels31 b n) (h : p ∈ B.val) : u p = v p := by
    calc
      u p = cf31GraftPath common (z p) :=
        (read p h).trans (cf31GraftPath_append31 common (branch p) 0)
      _ = v p := by
        have e := cf31GraftPath_sub31 common (z p) 0
        rw [sub_zero] at e
        exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)
  have hc : cf31ARRTWClusterCenter31 B.val u = cf31ARRTWClusterCenter31 B.val v := by
    apply Prod.ext
    · exact congrArg (fun t : ℝ => t / (B.val.card : ℝ))
        (Finset.sum_congr rfl (fun p hp' =>
          congrArg (fun d : ℝ × ℝ => d.1) (hr p hp')))
    · exact congrArg (fun t : ℝ => t / (B.val.card : ℝ))
        (Finset.sum_congr rfl (fun p hp' =>
          congrArg (fun d : ℝ × ℝ => d.2) (hr p hp')))
  have hm : cf31ARRTWClusterMoment31 B.val u = cf31ARRTWClusterMoment31 B.val v := by
    unfold cf31ARRTWClusterMoment31
    rw [hc]
    apply Finset.sum_congr rfl
    intro p h
    exact congrArg
      (fun d : ℝ × ℝ => let x := d - cf31ARRTWClusterCenter31 B.val v
        x.1^2+x.2^2) (hr p h)
  have hs : cf31ARRTWClusterShape31 B.val u j.val =
      cf31ARRTWClusterShape31 B.val v j.val := by
    unfold cf31ARRTWClusterShape31 cf31ARRTWClusterRadius31
    rw [hc,hm,hr j.val j.property]
  have hB : B.val.Nonempty := ⟨j.val,j.property⟩
  exact (cf31ARRTWOpenEllipsoid_at31 U B j).trans
    ((cf31ARRTWOpenClusterToRaw31 U B.val hB j.val).trans
      (hs.trans (cf31ARRTWClusterShape_affine31 B.val z a q hB
        (cf31GraftScale_pos31 common hp) j.val)))

#print axioms cf31ARRTWLeafClusterRadius_pos31
#print axioms cf31ARRTWOpenEllipsoid_ofGraftPrefix31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
