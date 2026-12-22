import HigherReconstruction.HR67VdBNativeTimeFrameSupport
import HigherReconstruction.HR67VdBChosenEtaCrossCornerMoment

/-! The native completed time block and the exact handoff of VdB's
total time equation. The single premise is the actual differential
of its total time vector, with the same eta moment and split sigma.
A weighted, marked time read on the full product is derived. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedQuotient CompletedGinzburg Literal
open scoped Classical BigOperators TensorProduct

universe u
variable {k I J : Type u} [Field k] [Fintype I]
variable (q : GradedQuiver I J)

theorem vdBSplitVertex_weightedSum (s : I → k) :
    (∑ i : I, s i • vdBSplitVertex k i) = s := by
  let act : (I → k) →+ (I → k) :=
    { toFun := fun t => s*t
      map_zero' := mul_zero _
      map_add' := fun t u => mul_add _ t u }
  have h := congrArg act (vdBSplitVertex_sum (k:=k) (I:=I))
  rw [map_sum] at h
  change (∑ i : I, s * vdBSplitVertex k i) = s * 1 at h
  simpa only [vdBSplitVertex_scalar, mul_one] using h

theorem vdBOriginalCompletedTimeMap_total :
    vdBOriginalCompletedTimeMap q (1 : I → k) = originalTotalTimeCoefficients (k:=k) q := by
  rw [← vdBSplitVertex_sum (k:=k) (I:=I), map_sum, originalTotalTimeCoefficients]
  exact Finset.sum_congr rfl (fun i _ => vdBOriginalCompletedTimeMap_mark (k:=k) q i)

def vdBWeightedOriginalSplitSigma (s : I → k) : (I → k) ⊗[k] (I → k) :=
  ∑ i : I, s i • (vdBSplitVertex k i ⊗ₜ[k] vdBSplitVertex k i)

section Chosen
variable {B W V : I → I → Type u}
  [∀ i j, AddCommGroup (W i j)] [∀ i j, Module k (W i j)]
  [∀ i j, AddCommGroup (V i j)] [∀ i j, Module k (V i j)]
  (basis : ∀ i j, Module.Basis (B i j) k (W i j))
  (eta : ∀ i j, V i j ≃ₗ[k] (W i j →ₗ[k] k))

theorem vdBChosenEtaTotalMoment_sigma_fixed (s : Finset (VdBChosenArrowIndex B)) :
    vdBOriginalNativeSigmaAction (PCDual.GZ.gamma (vdBChosenQuiver B))
        (vdBChosenEtaTotalMoment basis eta s) (vdBOriginalSplitSigma (k:=k) (I:=I)) =
      vdBChosenEtaTotalMoment basis eta s := by
  rw [vdBChosenEtaTotalMoment_sigma, vdBChosenEtaTotalMoment_isOriginal]
  funext p
  let ev : ((PCDual.GZ.gamma (vdBChosenQuiver B)).Path → k) →ₗ[k] k :=
    ⟨⟨fun x => x p, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change ev (∑ i : I, bracket (vdBChosenQuiver B) k s i) = _
  rw [map_sum]
  change (∑ i : I, bracket (vdBChosenQuiver B) k s i p) = _
  simp only [← originalUncutMoment_project, originalCoefficientVertex_left]
  rw [Finset.sum_eq_single_of_mem p.start (Finset.mem_univ p.start)]
  · exact if_pos rfl
  · intro i _ hi
    exact if_neg (Ne.symm hi)

theorem vdBOriginalCompletedTimeMap_d_weighted [Fintype (VdBChosenArrowIndex B)]
    (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma (vdBChosenQuiver B)))
    (h : E.d (vdBOriginalCompletedTimeMap (vdBChosenQuiver B) (1 : I → k)) =
        vdBOriginalNativeSigmaAction (PCDual.GZ.gamma (vdBChosenQuiver B))
          (vdBChosenEtaTotalMoment basis eta Finset.univ) (vdBOriginalSplitSigma (k:=k) (I:=I)))
    (s : I → k) :
    E.d (vdBOriginalCompletedTimeMap (vdBChosenQuiver B) s) =
      vdBOriginalNativeSigmaAction (PCDual.GZ.gamma (vdBChosenQuiver B))
        (vdBChosenEtaTotalMoment basis eta Finset.univ) (vdBWeightedOriginalSplitSigma s) := by
  have ht : E.d (originalTotalTimeCoefficients (k:=k) (vdBChosenQuiver B)) =
      originalUncutMoment (k:=k) (vdBChosenQuiver B) Finset.univ := by
    rw [← vdBOriginalCompletedTimeMap_total, h, vdBChosenEtaTotalMoment_sigma_fixed,
      vdBChosenEtaTotalMoment_isOriginal]
  have hr (i : I) : E.d (vdBOriginalCompletedTimeMap (vdBChosenQuiver B) (vdBSplitVertex k i)) =
      bracket (vdBChosenQuiver B) k Finset.univ i := by
    rw [vdBOriginalCompletedTimeMap_mark]
    have hs : Literal.atom (k:=k) (q:=PCDual.GZ.gamma (vdBChosenQuiver B)) i [PCDual.GZ.time i] =
        Literal.single (k:=k) (q:=vdBChosenQuiver B) i [PCDual.GZ.time i] := by
      funext p
      by_cases he : p.start = i ∧ p.arrows = [PCDual.GZ.time i]
      · simp [Literal.atom, Literal.single, he]
      · simp [Literal.atom, Literal.single, he]
    exact (congrArg (fun z => E.d z) hs).trans
      (originalTime_from_total_moment (vdBChosenQuiver B) E ht i)
  conv_lhs => rw [← vdBSplitVertex_weightedSum s]
  rw [vdBWeightedOriginalSplitSigma]
  simp only [map_sum, map_smul, hr, vdBChosenEtaTotalMoment_primitive]
  apply Finset.sum_congr rfl
  intro i _
  simp

end Chosen

#print axioms vdBSplitVertex_weightedSum
#print axioms vdBOriginalCompletedTimeMap_total
#print axioms vdBChosenEtaTotalMoment_sigma_fixed
#print axioms vdBOriginalCompletedTimeMap_d_weighted
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
