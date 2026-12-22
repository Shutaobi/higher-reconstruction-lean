import HigherReconstruction.DiagonalGradedMixed
import HigherReconstruction.DiagonalWickLifts

/-!
# Integer weights on both sides of the literal symbol projection

No finite-dimensionality of the whole totalization. Each mixed
symbol is a finite sum of homogeneous words; the individual operators
are recovered by the existing matrix coefficient projections.
-/
namespace HigherReconstruction.DiagonalWord
noncomputable section
open CompletedDiagonalOperators CompletedDiagonalCliffordMap CompletedDiagonalFormal
open CompletedDiagonalSpecialization CompletedDiagonalSymbol CompletedMixedReduction
open CompletedMixedCoordinates CorrectedCycleLifts CorrectedLiftProduct
open FormalDiagonalHessian FormalSeriesPartial KoszulHessian SpecializedDiagonalWeights
open DiagonalWeights DiagonalEnd
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
open DiagonalWick
variable (F : P k I)

abbrev cut (n : ℤ) (t : Obj k I) :=
  pickOp (extB k I) (DiagonalWeights.weight (Fintype.card (Option I))) n t

omit [DecidableEq I] in
theorem cut_on {m : ℤ} {t : Obj k I} (h : deg m t) (n : ℤ) :
    cut n t = if m=n then t else 0 := pickOp_on _ _ h n

omit [DecidableEq I] in
theorem cut_degree (n : ℤ) (t : Obj k I) : deg n (cut n t) :=
  pickOp_degree _ _ _ _

omit [DecidableEq I] in
theorem cut_add (n : ℤ) (x y : Obj k I) :
    cut n (x+y) = cut n x + cut n y := pickOp_add _ _ _ _ _

theorem by_quantized (p : Obj k I → Prop)
    (hadd : ∀ x y, p x → p y → p (x+y))
    (hform : ∀ {n} {z : mixedExt k I}, Form (Letter k I) n z → p ((diagonalSymbol F).symm z))
    (t : Obj k I) : p t := by
  obtain ⟨z,rfl⟩ := (diagonalSymbol F).symm.surjective t
  induction symbol_mix z with
  | pure h => exact hform h
  | add _ _ i j => rw [map_add]; exact hadd _ _ i j

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 90000 in
theorem project_add (x y : Obj k I) :
    projectEnd F (x+y) = projectEnd F x + projectEnd F y := by
  unfold projectEnd
  rw [map_add,map_add]

theorem project_zero : projectEnd F 0 = 0 := by
  simpa only [sub_self] using project_sub F 0 0

theorem lift_degree {n : ℤ} {z : targetExt k I} (h : Form (Axis k I) n z) :
    deg n (liftEnd F z) := quantized F (lift_form h)

set_option maxHeartbeats 500000 in
theorem project_cut (n : ℤ) (t : Obj k I) :
    Form (Axis k I) n (projectEnd F (cut n t)) := by
  refine by_quantized F (fun a => Form (Axis k I) n (projectEnd F (cut n a))) ?_ ?_ t
  · intro x y hx hy
    rw [cut_add,project_add]
    exact hx.add hy
  · intro m z h
    rw [cut_on (quantized F h)]
    split
    · next e =>
      subst m
      unfold projectEnd
      rw [LinearEquiv.apply_symm_apply]
      exact project_form h
    · rw [project_zero]; exact .zero _ _

theorem project_degree {n : ℤ} {t : Obj k I} (h : deg n t) :
    Form (Axis k I) n (projectEnd F t) := by
  have e := project_cut F n t
  rwa [cut_on h,if_pos rfl] at e

theorem cut_delta (n : ℤ) (t : Obj k I) :
    cut (n+1) (diff F t) = diff F (cut n t) := by
  refine by_quantized F (fun a => cut (n+1) (diff F a) = diff F (cut n a)) ?_ ?_ t
  · intro x y hx hy
    rw [map_add,cut_add,cut_add,map_add,hx,hy]
  · intro m z h
    have hq := quantized F h
    rw [cut_on (delta_degree (embedPotential F) m _ hq),cut_on hq]
    by_cases e : m=n
    · subst m; rw [if_pos rfl,if_pos rfl]
    · rw [if_neg (by omega),if_neg e,map_zero]

theorem lift_primitive {n : ℤ} {t : Obj k I} (h : deg (n+1) t)
    {z : Obj k I} (hz : diff F z = t) : diff F (cut n z) = t := by
  rw [← cut_delta,hz,cut_on h,if_pos rfl]

#print axioms lift_degree
#print axioms project_degree
#print axioms lift_primitive
end
end HigherReconstruction.DiagonalWord
